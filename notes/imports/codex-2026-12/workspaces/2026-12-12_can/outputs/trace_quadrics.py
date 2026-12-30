"""Generate the 34 quadrics in real-points.md using integer arithmetic.

Python 3.10+. Use --json FILE for a sparse list of terms [i,j,c] denoting
c*X_i*X_j with X_0=1. Use --check to test a real witness with mpmath.
"""
import argparse
import json
from collections import defaultdict
from itertools import product
from pathlib import Path


# Basis 1,Y,...,Y^4,S,SY,...,SY^4. Y^5 = sum REL[j] Y^j.
REL = [52890, -105780, -52890, 6880, 215]


def f(x):
    return x**5 - sum(c*x**j for j, c in enumerate(REL))


def structure(i, j):
    power = i % 5 + j % 5
    s = i // 5 + j // 5
    v = [0]*10
    v[power] = 1
    if s == 2:
        s = 0
        v[power], v[power+1] = -100, 1
    for k in range(9, 4, -1):
        for a, c in enumerate(REL):
            v[k-5+a] += v[k]*c
    return [0]*(5*s) + v[:5] + [0]*(5-5*s)


I = range(10)
MUL = [[structure(i, j) for j in I] for i in I]
TR = [sum(MUL[i][j][j] for j in I) for i in I]
TS = [sum(a*b for a, b in zip(TR, MUL[5][j])) for j in I]
assert TR[0] == 10 and TS[5] == -570
assert not any(TR[5:] + TS[:5])
INTERVALS = [(-40,-30), (-3,-2), (0,1), (5,10), (215,260)]
assert all(f(a)*f(b) < 0 for a,b in INTERVALS)
assert all(c % 5 == 0 for c in REL) and REL[0] % 25


def build():
    # All coordinates of z,w,v,r have common denominator D. For z eliminate
    # both the 1 and S coordinates. For the other vectors eliminate only 1.
    D = 570
    names = ["1"]
    vectors, free = [], []
    for name in "zwvr":
        v = [{} for _ in I]
        for j in range(1,10):
            if j == 5 and name == "z":
                continue
            a = len(names)
            names.append(name + str(j))
            free.append((len(vectors), j))
            v[j][a] = D
            v[0][a] = -(D//TR[0])*TR[j]
            if name == "z":
                v[5][a] = -(D//TS[5])*TS[j]
        if name == "z":
            v[5][0] = D//TS[5]
        for weights, value in [(TR,0)] + ([(TS,D)] if name=="z" else []):
            for a in range(len(names)):
                assert sum(weights[j]*v[j].get(a,0) for j in I) == (value if a==0 else 0)
        vectors.append(v)
    equations = []

    def add(left, right, target=None):
        rows = [defaultdict(int) for _ in range(1 if target is None else 10)]
        for i,j in product(I, repeat=2):
            coeffs = MUL[i][j]
            if target is None:
                coeffs = [sum(a*b for a,b in zip(coeffs,TR))]
            for k,c in enumerate(coeffs):
                if c:
                    for a,u in left[i].items():
                        for b,v in right[j].items():
                            rows[k][min(a,b),max(a,b)] += c*u*v
        if target is not None:
            for j in I:
                for a,c in target[j].items():
                    rows[j][0,a] -= c*D
        for row in rows:
            equations.append([[a,b,c] for (a,b),c in sorted(row.items()) if c])

    for j in range(3):
        add(vectors[0], vectors[j], vectors[j+1])
    for vector in vectors:
        add(vectors[3], vector)
    assert len(names)==36 and len(equations)==34 and all(equations)
    return names, equations, free


def check(equations, free):
    import mpmath as mp
    mp.mp.dps = 140
    roots = [mp.findroot(f, (a,b), solver="bisect", maxsteps=600) for a,b in INTERVALS]
    assert max(abs(f(y)) for y in roots) < mp.mpf("1e-115")
    points, values = [], []
    for j,y in enumerate(roots):
        s = mp.sqrt(y-100)
        points.extend([(y,s),(y,-s)])
        if j<4:
            z = mp.expjpi(mp.mpf(2*(j+1))/9)
            values.extend([z,mp.conj(z)])
        else:
            values.extend([mp.mpf(1),mp.mpf(0)])
    scale = sum(s*z for (_,s),z in zip(points,values))
    assert abs(scale)>1 and abs(mp.im(scale)) < mp.mpf("1e-115")
    V = mp.matrix([[y**(j%5)*s**(j//5) for j in I] for y,s in points])
    coefficients = [mp.lu_solve(V,mp.matrix([(z/scale)**k for z in values])) for k in range(1,5)]
    assert max(abs(mp.im(c)) for vector in coefficients for c in vector) < mp.mpf("1e-110")
    x = [mp.mpf(1)] + [mp.re(coefficients[a][j]) for a,j in free]
    residuals = []
    jac = mp.matrix(34,35)
    for k,row in enumerate(equations):
        terms = [c*x[a]*x[b] for a,b,c in row]
        residuals.append(abs(mp.fsum(terms))/max(1,mp.fsum(abs(t) for t in terms)))
        for a,b,c in row:
            if a:
                jac[k,a-1] += c*x[b]
            if b:
                jac[k,b-1] += c*x[a]
    singular = mp.svd(jac,compute_uv=False)
    assert max(residuals) < mp.mpf("1e-100")
    assert singular[33]/singular[0] > mp.mpf("1e-80")
    print("Maximum scaled residual",mp.nstr(max(residuals),6))
    print("Jacobian smallest/largest singular value",mp.nstr(singular[33]/singular[0],6))
    print("Numerical real witness only. Membership in M is unproved.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json",type=Path)
    parser.add_argument("--check",action="store_true")
    args = parser.parse_args()
    names, equations, free = build()
    print(len(equations),"equations in",len(names)-1,"variables")
    if args.json:
        data = {"variables": names, "equations": equations,
                "format": "Each row sums c*X_i*X_j to zero for triples [i,j,c]. X_0=1."}
        args.json.write_text(json.dumps(data),encoding="utf-8")
    if args.check:
        check(equations, free)
