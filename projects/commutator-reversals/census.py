"""Independent integer reproduction of Table 1 and the adjacent tests at 211.

Run python3 census.py --jobs 4 in this project. After a Lake build, add
--compare-lean to check every digit against the Lean executable.
The only inputs used to generate the scores are the degree and the
defining inequalities. This is a runtime check. The proof
of the stopping rule is in Reversals/StopRule.lean.
"""
from __future__ import annotations
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from itertools import groupby, pairwise
from math import comb
from hashlib import sha256
import argparse
import time
import os
import subprocess
from pathlib import Path

from check_values import value, rows


def universe(n):
    return [(i, j, n-i-j) for i in range(2, n//3+1)
            for j in range(i, (n-i)//2+1)]


def require(ok, what):
    if not ok:
        raise ArithmeticError(what)


def exits(scores, n):
    """Group tied scores, then take prefix maxima in both orders."""
    m = n//3
    result = {}
    for sign in ('lower', 'upper'):
        ordered = sorted(scores, key=scores.get, reverse=sign == 'upper')
        past = 0
        for _, group in groupby(ordered, key=scores.get):
            group = list(group)
            current = max(t[0] for t in group)
            if current <= past < m:
                for t in group:
                    require(t not in result, 'both directions assigned')
                    result[t] = (sign, past)
            past = max(current, past)
    return result


def direct(scores, n):
    """Second check using all thresholds, with strict inequalities."""
    m = n//3
    lo = {}
    hi = {}
    for q in range(2, m+1):
        feasible = [v for t, v in scores.items() if t[0] >= q]
        lo[q] = min(feasible)
        hi[q] = max(feasible)
    result = {}
    for t, v in scores.items():
        found = [('lower', q) for q in range(2, m) if lo[q] < v < lo[q+1]]
        found += [('upper', q) for q in range(2, m) if hi[q] > v > hi[q+1]]
        if found:
            require(len(found) == 1, 'two exits')
            result[t] = found[0]
        else:
            require(any(v in (lo[q], hi[q]) for q in range(2, m+1)),
                    'unclassified target away from every endpoint')
    return result


def verify(scores):
    n = 211
    require(len(scores) == 3605 and min(scores.values()) > 0, 'universe or sign')
    common = [(t, x) for t, x in rows() if sum(t) == n]
    require(len(common) == 66 and all(scores[t] == x for t, x in common),
            'disagreement with the 66 rows')
    out = exits(scores, n)
    require(out == direct(scores, n), 'disagreement between exit tests')
    cells = Counter()
    for (i, j, _), (sign, q) in out.items():
        require(i <= q < n//3, 'infeasible exit')
        cells[(sign, int(i < q)+int(j < q))] += 1
    for sign, expected in [('lower', (1717, 3, 1)), ('upper', (1751, 59, 5))]:
        got = tuple(cells[sign, col] for col in range(3))
        require(got == expected, (sign, got))
        print(sign, got)
    require(len(scores)-len(out) == 69, 'endpoint count')
    print('All 3605 targets checked by both rules. Endpoint cases:', len(scores)-len(out))

    opponents = {t: scores[t, t, n-2*t] for t in range(4, (n-1)//3+1, 2)}
    targets = [(i, j, l) for i, j, l in scores if i%2 == 0 and j%2 == 1 and
               j > i and 3*(j+3) < n]
    tests = 0
    changes = []
    for i, j, l in targets:
        a = scores[i, j, l]
        seq = [t for t in opponents if t > j]
        require(all(a != opponents[t] for t in seq), 'target-opponent tie')
        for t, u in pairwise(seq):
            tests += 1
            if (opponents[t] < a) != (opponents[u] < a):
                changes.append((i, j, t, opponents[t] < a))
    require((len(targets), len(opponents), tests) == (561, 34, 6545), 'test sizes')
    require(changes == [(56, 61, 62, True)], changes)
    print(len(targets), 'targets,', len(opponents), 'opponents,', tests,
          'adjacent comparisons. Changes (i,j,t,increasing):', changes)
    dim = comb(n, 62)-comb(n, 61)
    require(10925*10**50 <= dim < 10935*10**50, 'dimension rounding')
    print('D_211(62) =', dim)
    stream = ''.join(f'{i},{j},{l},{scores[i,j,l]}\n' for i, j, l in sorted(scores))
    print('SHA256 of sorted CSV (i,j,l,score), ASCII, LF, no header:',
          sha256(stream.encode('ascii')).hexdigest())


def compare_lean(scores):
    exe = Path(__file__).resolve().parent/'.lake'/'build'/'bin'/('recheck.exe' if os.name == 'nt' else 'recheck')
    print('Comparing all rows against recheck --census', flush=True)
    with subprocess.Popen([str(exe), '--census'], stdout=subprocess.PIPE,
                          text=True, encoding='ascii') as task:
        try:
            for k, (t, row) in enumerate(zip(sorted(scores), task.stdout, strict=True), 1):
                reference = ','.join(map(str, (*t, scores[t])))
                require(row.rstrip('\n') == reference, f'census mismatch at {t}')
                if k % 250 == 0:
                    print('Matched', k, 'rows', flush=True)
            require(task.wait() == 0, 'Lean computation failed')
        except BaseException:
            if task.poll() is None:
                task.terminate()
            raise
    print(f'All {len(scores)} integer rows agree with the Lean executable.')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--jobs', type=int, default=1)
    p.add_argument('--compare-lean', action='store_true', help='also run the full Lean census')
    args = p.parse_args()
    t0 = time.monotonic()
    types = universe(211)
    scores = {}
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for t, f in zip(types, pool.map(value, types), strict=True):
            scores[t] = f
            if len(scores) % 250 == 0:
                print(len(scores), '/', len(types), flush=True)
    verify(scores)
    if args.compare_lean:
        compare_lean(scores)
    print(f'Completed in {time.monotonic()-t0:.1f} s')


if __name__ == '__main__':
    main()
