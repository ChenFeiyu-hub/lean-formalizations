"""Recompute the integer inputs for Reversals/Examples.lean.

Standard-library Python 3.10+. Run from this directory:
  python check_values.py
  python check_values.py --all --jobs 4

The full check includes degree 639 and is substantially slower. No network
or input files other than Reversals/Values.lean are used. Python calculations
are not Lean proofs. See the proof guide for the precise boundary.
"""
from __future__ import annotations
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from itertools import permutations, product
from math import factorial, prod
from pathlib import Path
import argparse
import re
import time


@lru_cache(maxsize=None)
def hooks(length):
    # A hole with depth u is filled at height v+1 above the initial interval.
    return [(u, length-1-u, (-1)**u * factorial(u) * factorial(length-1-u) * length)
            for u in range(length)]


def divide(a, b):
    q, r = divmod(a, b)
    if r:
        raise ArithmeticError("nonintegral signed hook product")
    return q


def literal(parts):
    """Direct formula Beads.triple for a small input. No grouping of assignments."""
    n = sum(parts)
    f = [factorial(i) for i in range(2*n+1)]
    result = 0
    for p in product(range(n+1), repeat=3):
        beads = list(range(n, -1, -1))
        for j, length in zip(p, parts):
            beads[j] += length
        if len(set(beads)) != n+1:
            continue
        den = prod(x-y for i, x in enumerate(beads) for y in beads[i+1:])
        result += divide(prod(f[x] for x in beads), den)
    return result


def cross(u, v, t, w):
    # For two holes n-u,n-t moved to n+1+v,n+1+w, cancellation in
    # the Vandermonde quotient leaves this pairwise ratio.
    return (1+v+t)*(1+w+u), (u-t)*(v-w)


def two(a, b, internal=None):
    # A two-edge path of lengths internal, a-internal has an intermediate
    # start at depth u-internal. It must not be the other chain's start.
    res = 0
    for u, v, f in hooks(a):
        if internal is not None and u < internal:
            continue
        for t, w, g in hooks(b):
            if u == t or v == w or (internal is not None and u-internal == t):
                continue
            num, den = cross(u, v, t, w)
            res += divide(f*g*num, den)
    return res


def three(a, b, c):
    # Three distinct starts, all endpoints outside the original interval.
    # No conjugate or parity reduction is used.
    res = 0
    C = hooks(c)
    right = [[cross(t, w, j, k) for j, k, _ in C] for t, w, _ in hooks(b)]
    for u, v, f in hooks(a):
        left = []
        for j, k, z in C:
            num, den = cross(u, v, j, k)
            left.append((z*num, den))
        for t, w, g in hooks(b):
            if u == t or v == w:
                continue
            num, den = cross(u, v, t, w)
            fg = num*f*g
            for (h, d), (r, s) in zip(left, right[t]):
                if d and s:
                    res += divide(fg*h*r, den*d*s)
    return res


def value(parts):
    """Group the labelled assignments by their occupied starting beads.

    A nonzero assignment gives disjoint chains of occupied starts ending
    above n. Collapsing a chain of k edges changes the row order by a
    k-cycle, giving the factor (-1)^(k-1). The start depth must be at
    least the sum of lengths before the last edge. There are only three
    labels. Permutations below permute labels, including equal lengths.
    """
    n = sum(parts)
    # One distinct start.
    result = sum(f for _, _, f in hooks(n))
    # Two starts, with labels grouped into one pair and one singleton.
    for i in range(3):
        a, b = n-parts[i], parts[i]
        result += two(a, b)
        for first in (a, b):
            result -= sum(f for u, _, f in hooks(n) if u >= first)
    # Three starts and three separate chains.
    result += three(*parts)
    # Three starts and either two chains or just one.
    for a, b, c in permutations(parts):
        result -= two(a+b, c, internal=a)
        result += sum(f for u, _, f in hooks(n) if u >= a+b)
    return result


def rows():
    text = (Path(__file__).resolve().parent/'Reversals'/'Values.lean').read_text('utf8')
    data = re.findall(r'\(⟨(\d+), (\d+), (\d+)⟩, (\d+)\)', text)
    out = [(tuple(map(int, r[:3])), int(r[3])) for r in data]
    counts = {25: 8, 41: 17, 59: 11, 211: 66, 639: 28}
    if len(dict(out)) != len(out) or len(out) != sum(counts.values()):
        raise ValueError("missing or duplicate rows")
    for n, count in counts.items():
        if sum(sum(t) == n for t, _ in out) != count:
            raise ValueError(f"check the rows for n={n}")
    return out


def check(row):
    t, expected = row
    found = value(t)
    if found != expected:
        raise ValueError(f"integer mismatch at {t}")
    if sum(t) <= 25 and literal(t) != expected:
        raise ValueError(f"ungrouped formula mismatch at {t}")
    return t


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--all', action='store_true', help='include n=211 and n=639')
    parser.add_argument('--jobs', type=int, default=1)
    args = parser.parse_args()
    start = time.monotonic()
    data = [r for r in rows() if args.all or sum(r[0]) <= 59]
    with ProcessPoolExecutor(max_workers=args.jobs) as executor:
        for i, t in enumerate(executor.map(check, data), 1):
            print(i, '/', len(data), t, 'OK', flush=True)
    print(f"All {len(data)} rows agree, {time.monotonic()-start:.1f} s")


if __name__ == '__main__':
    main()
