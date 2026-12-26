"""Macaulay-matrix emptiness test for the level-13 uniform landing system.

Reads the equations written by level13_uniform.gp (one polynomial per line, as a list of
[exponent vector, coefficient mod p]) and checks whether the degree-d part of the ideal is
everything. Full rank mod p implies full rank over Q, so the projective variety is empty
over C. Backend: python-flint nmod_mat (FLINT), used because the systems are too large to
pass to the Wolfram tools.
Usage: py -I level13_macaulay.py FILE DMAX [DMIN]
"""
import ast, itertools, sys
from math import comb
import flint

def monomials(n, d):
    for c in itertools.combinations_with_replacement(range(n), d):
        e = [0] * n
        for i in c:
            e[i] += 1
        yield tuple(e)

def main(path, dmax, dmin=1):
    lines = open(path).read().split("\n")
    head = dict(kv.split("=") for kv in lines[0].strip().strip(";").split(";"))
    p, n = int(head["p"]), int(head["nvars"])
    polys = []
    for ln in lines[1:]:
        ln = ln.strip()
        if not ln:
            continue
        terms = [(tuple(e), c % p) for e, c in ast.literal_eval(ln)]
        deg = sum(terms[0][0])
        polys.append((deg, terms))
    print(f"{path}: p={p} w={head['w']} vars={n} linear eqs dropped={head['linear']} "
          f"equations={len(polys)} degrees={sorted(set(d for d, _ in polys))}")
    single = [t[0][0] for d, t in polys if len(t) == 1]
    if single:
        print("  single-term equations:", single)
    for d in range(dmin, dmax + 1):
        cols = {m: i for i, m in enumerate(monomials(n, d))}
        rows = []
        for deg, terms in polys:
            if deg > d:
                continue
            for m in monomials(n, d - deg):
                rows.append({cols[tuple(a + b for a, b in zip(e, m))]: c for e, c in terms})
        if not rows:
            print(f"  d={d}: no rows")
            continue
        M = flint.nmod_mat(len(rows), len(cols), p)
        for r, row in enumerate(rows):
            for cidx, c in row.items():
                M[r, cidx] = c
        rk = M.rank()
        print(f"  d={d}: columns={len(cols)} rows={len(rows)} rank={rk} deficiency={len(cols) - rk}",
              flush=True)
        if rk == len(cols):
            print(f"  EMPTY: the ideal contains every monomial of degree {d}")
            return
    print("  not decided up to degree", dmax)

if __name__ == "__main__":
    main(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else 1)
