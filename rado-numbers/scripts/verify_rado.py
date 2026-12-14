"""Independent check of the result files for the 2-colour Rado numbers of x_1^2 + ... + x_n^2 = z^2 (OEIS A250026).

Shares nothing with the Rust code. For each file `a<n>.txt` it checks that the stated value N is right:

  lower bound  the colouring of 1..N-1 in the file has no solution in one colour (tested here from scratch);
  upper bound  every listed solution really is one (the counts add up to n, the squares to z^2), and the
               clauses "these numbers are not all one colour" built from them have no satisfying colouring of
               1..N, shown by a small search written here.

Usage: python scripts/verify_rado.py <folder> [first_n last_n] [lower]
"""
import os
import re
import sys

sys.setrecursionlimit(100000)


def class_has_solution(cls, n):
    """Does the ascending list cls hold x_1..x_n, z (repeats allowed among the x) with sum of squares z^2?

    With b the smallest member, a solution is z^2 - n*b^2 written as a sum of at most n steps x^2 - b^2.
    `reach` is a bit set of the totals reachable with at most j steps, grown until j = n or it stops changing.
    """
    if not cls:
        return None
    b, top = cls[0], cls[-1]
    limit = top * top - n * b * b
    if limit < 0:
        return None
    mask = (1 << (limit + 1)) - 1
    steps = [x * x - b * b for x in cls[1:] if x * x - b * b <= limit]
    reach = 1
    for _ in range(n):
        new = reach
        for s in steps:
            new |= reach << s
        new &= mask
        if new == reach:
            break
        reach = new
    for z in cls:
        t = z * z - n * b * b
        if t >= 0 and (reach >> t) & 1:
            return z
    return None


def colouring_ok(col, n):
    red = [i + 1 for i, c in enumerate(col) if c == 'R']
    blue = [i + 1 for i, c in enumerate(col) if c == 'B']
    return class_has_solution(red, n) is None and class_has_solution(blue, n) is None


def unsatisfiable(nvars, clauses):
    """Plain backtracking search with unit propagation. Literals are +v / -v. True if no assignment exists."""
    occurs = {}
    for ci, c in enumerate(clauses):
        for lit in c:
            occurs.setdefault(lit, []).append(ci)
    value = {}

    def assign(lit, trail):
        """Sets lit true and propagates. Returns False on a conflict."""
        queue = [lit]
        while queue:
            l = queue.pop()
            v = abs(l)
            if v in value:
                if value[v] != (l > 0):
                    return False
                continue
            value[v] = l > 0
            trail.append(v)
            for ci in occurs.get(-l, ()):
                unassigned = None
                satisfied = False
                count = 0
                for m in clauses[ci]:
                    mv = value.get(abs(m))
                    if mv is None:
                        count += 1
                        unassigned = m
                    elif mv == (m > 0):
                        satisfied = True
                        break
                if satisfied:
                    continue
                if count == 0:
                    return False
                if count == 1:
                    queue.append(unassigned)
        return True

    def search():
        # Branch on the unassigned variable in the shortest open clause.
        best = None
        best_len = 10 ** 9
        for c in clauses:
            open_lits = []
            sat = False
            for m in c:
                mv = value.get(abs(m))
                if mv is None:
                    open_lits.append(m)
                elif mv == (m > 0):
                    sat = True
                    break
            if sat:
                continue
            if len(open_lits) < best_len:
                best_len = len(open_lits)
                best = open_lits
                if best_len <= 2:
                    break
        if best is None:
            return True  # every clause satisfied: a colouring exists
        for lit in (best[0], -best[0]):
            trail = []
            if assign(lit, trail) and search():
                return True
            for v in trail:
                del value[v]
        return False

    trail = []
    for c in clauses:
        if len(c) == 1 and not assign(c[0], trail):
            return True
    return not search()


def check_file(path):
    lines = open(path).read().split('\n')
    n = int(lines[0].split()[1])
    value = int(lines[1].split()[1])
    parts = lines[2].split()
    col = parts[1] if len(parts) > 1 else ''
    assert len(col) == value - 1, 'the colouring does not cover 1..N-1'
    assert colouring_ok(col, n), 'the colouring has a solution in one colour'
    clauses = [[1]]  # swapping the two colours changes nothing, so 1 may be red
    seen = set()
    for line in lines[3:]:
        if not line.startswith('solution'):
            continue
        m = re.match(r'solution (\d+) : (.*)', line)
        z = int(m.group(1))
        used = [tuple(int(t) for t in p.split('x')) for p in m.group(2).split()]
        assert sum(c for _, c in used) == n, 'a listed solution does not have n terms'
        assert sum(c * v * v for v, c in used) == z * z, 'a listed solution does not add up'
        members = tuple(sorted(set([v for v, _ in used] + [z])))
        assert members[-1] <= value
        if members in seen:
            continue
        seen.add(members)
        clauses.append([v for v in members])
        clauses.append([-v for v in members])
    if not LOWER_ONLY:
        assert unsatisfiable(value, clauses), 'the clauses can be satisfied: no upper bound'
    return n, value, len(seen)


LOWER_ONLY = False


def main():
    global LOWER_ONLY
    if 'lower' in sys.argv:
        LOWER_ONLY = True  # colouring and listed solutions only; the search for the upper bound is skipped
        sys.argv.remove('lower')
    folder = sys.argv[1]
    lo = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    hi = int(sys.argv[3]) if len(sys.argv) > 3 else 10 ** 9
    files = []
    for name in os.listdir(folder):
        m = re.fullmatch(r'a(\d+)\.txt', name)
        if m and lo <= int(m.group(1)) <= hi:
            files.append((int(m.group(1)), os.path.join(folder, name)))
    files.sort()
    out = []
    for n, path in files:
        n, value, used = check_file(path)
        out.append((n, value))
        print(f'a({n}) = {value}  verified ({used} solutions used)', flush=True)
    print(f'{len(out)} values verified')


if __name__ == '__main__':
    main()
