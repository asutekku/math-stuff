"""Upper bounds of the result files, re-proved with established SAT solvers (python-sat: CaDiCaL 1.5.3, Glucose 4).

Shares nothing with the Rust code and nothing with verify_rado.py. For each file `a<n>.txt` with value N:

  1. every listed solution is checked by arithmetic (n terms, squares add up to z^2, nothing above N);
  2. each gives the two clauses "these numbers are not all red / not all blue"; with "1 is red" (the colours
     can be swapped) both solvers must report that 1..N has no colouring: that is the upper bound a(n) <= N;
  3. as a guard against a clause set that is unsatisfiable for a wrong reason, the clauses that only mention
     1..N-1 must be satisfied by the colouring in the file (flipped so that 1 is red), and satisfiable for both
     solvers.

The lower bound (the colouring has no solution at all) is the job of verify_rado.py.

Needs: pip install python-sat.   Usage: python scripts/verify_pysat.py <folder> [first_n last_n]
"""
import os
import re
import sys

from pysat.solvers import Solver

SOLVERS = ('cadical153', 'glucose4')


def check_file(path):
    lines = open(path).read().split('\n')
    n = int(lines[0].split()[1])
    top = int(lines[1].split()[1])
    parts = lines[2].split()
    col = parts[1] if len(parts) > 1 else ''
    assert lines[0].split()[0] == 'n' and lines[1].split()[0] == 'value' and len(col) == top - 1
    sets = set()
    for line in lines[3:]:
        if not line.startswith('solution'):
            assert line.strip() == '', 'unexpected line'
            continue
        m = re.fullmatch(r'solution (\d+) : ((?:\d+x\d+ ?)+)', line.strip())
        assert m, 'a solution line does not parse'
        z = int(m.group(1))
        used = [tuple(int(t) for t in p.split('x')) for p in m.group(2).split()]
        assert all(v >= 1 and c >= 1 for v, c in used)
        assert sum(c for _, c in used) == n, 'a listed solution does not have n terms'
        assert sum(c * v * v for v, c in used) == z * z, 'a listed solution does not add up'
        members = frozenset([v for v, _ in used] + [z])
        assert max(members) <= top
        sets.add(members)

    def clauses(limit):
        out = [[1]]
        for s in sets:
            if max(s) <= limit:
                out.append(sorted(s))
                out.append([-v for v in sorted(s)])
        return out

    full = clauses(top)
    below = clauses(top - 1)
    if top > 1:
        red_is = col[0]  # flip so that 1 is red
        truth = [None] + [c == red_is for c in col]
        for c in below:
            assert any(truth[abs(l)] == (l > 0) for l in c), 'the colouring in the file breaks a clause'
    for name in SOLVERS:
        with Solver(name=name, bootstrap_with=full) as s:
            assert s.solve() is False, f'{name}: the clauses can be satisfied, no upper bound'
        if top > 1:
            with Solver(name=name, bootstrap_with=below) as s:
                assert s.solve() is True, f'{name}: no colouring of 1..N-1 for the same clauses'
    return n, top, len(sets)


def main():
    folder = sys.argv[1]
    lo = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    hi = int(sys.argv[3]) if len(sys.argv) > 3 else 10 ** 9
    files = []
    for name in os.listdir(folder):
        m = re.fullmatch(r'a(\d+)\.txt', name)
        if m and lo <= int(m.group(1)) <= hi:
            files.append((int(m.group(1)), os.path.join(folder, name)))
    files.sort()
    for _, path in files:
        n, top, used = check_file(path)
        print(f'a({n}) <= {top}  both solvers agree ({used} distinct solution sets)', flush=True)
    print(f'{len(files)} files checked')


if __name__ == '__main__':
    main()
