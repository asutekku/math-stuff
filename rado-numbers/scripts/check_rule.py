"""Checks the lower bounds and the conjectured rule from terms.txt and blocks.txt alone. Uses no Rust code.

1. Four-run colourings. For each line "n L k b c d" of blocks.txt the colouring "1..k red, b blue, c red,
   d blue" of 1..L-1 is built and tested from scratch for a solution in one colour. It has none, so
   a(n) >= L. Where L = a(n) this is the lower bound of the term. The script lists the n with L < a(n).
2. The explicit rule F(n) (see README.md) is compared with a(n).

Run from the folder that holds terms.txt:   python scripts/check_rule.py [first_n last_n]
"""
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from verify_rado import colouring_ok  # the exact test for "no solution in one colour"


def read_table(path):
    rows = {}
    for line in open(path):
        if line.strip() and not line.startswith('#'):
            nums = [int(x) for x in line.split()]
            rows[nums[0]] = nums[1:]
    return rows


def z_q(n, q):
    """Least z such that z^2 is a sum of n squares of integers in q..z."""
    z = math.isqrt(n * q * q - 1) + 1
    while True:
        t = z * z - n * q * q
        steps = [x * x - q * q for x in range(q + 1, z) if x * x - q * q <= t]
        best = [0] + [10 ** 9] * t
        for s in steps:
            for v in range(s, t + 1):
                if best[v - s] + 1 < best[v]:
                    best[v] = best[v - s] + 1
        if best[t] <= n:
            return z
        z += 1


def rule(n):
    s = math.isqrt(n - 1) + 1
    q = s + 1 if (s * s - n) in (1, 2, 4, 5, 7, 10, 13) else s
    return z_q(n, q) + 1


def main():
    lo = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    hi = int(sys.argv[2]) if len(sys.argv) > 2 else 10 ** 9
    a = {n: v[0] for n, v in read_table('terms.txt').items()}
    blocks = read_table('blocks.txt')

    short = []
    tested = 0
    for n in sorted(blocks):
        if not lo <= n <= hi:
            continue
        L, k, b, c, d = blocks[n]
        col = 'R' * k + 'B' * b + 'R' * c + 'B' * d
        assert len(col) == L - 1, n
        assert colouring_ok(col, n), f'n = {n}: the four-run colouring has a solution in one colour'
        assert L <= a[n], f'n = {n}: a valid colouring longer than a(n) - 1'
        if L < a[n]:
            short.append((n, a[n], L))
        tested += 1
    print(f'{tested} four-run colourings tested, none has a solution in one colour')
    print('n where the four-run colouring is shorter than the best one, as (n, a(n), L):', short)

    bad = []
    count = 0
    for n in sorted(a):
        if n < 15 or not lo <= n <= hi:
            continue
        f = rule(n)
        assert f <= a[n], n
        if f != a[n]:
            bad.append((n, a[n], f))
        count += 1
    print(f'rule F(n) compared with a(n) for {count} values of n >= 15')
    print('n where F(n) < a(n), as (n, a(n), F(n)):', bad)


if __name__ == '__main__':
    main()
