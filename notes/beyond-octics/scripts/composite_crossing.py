"""Composite crossing endpoint: graph y=E(x) against rotated graph x=H(y), E,H sextics.
Crossings are the roots of H(E(x)) - x (degree 36).

Part A [numerical]: near Chebyshev data (36 real crossings), the map
  (E,H) in R^14  ->  (12 chosen real crossings)
has Jacobian rank 12, so every nearby totally real degree-12 root set is reached
by real (E,H) (over R, not over P).
Part B: writes the msolve input for the fibre over a fixed field K=F_p[x]/(f):
  unknowns e1..e5 (E = x^6+e5 x^5+...+e1 x, normalised by y-affine maps), h0..h6,
  equations H(E(theta)) = theta in K (12 equations).
Usage: python3 composite_crossing.py A | B <p> <seed> <outfile> [d]  (d = degree of E,H; field degree 2d)
"""
import sys, random

def partA(seed=3):
    import mpmath as mp
    mp.mp.dps = 60
    random.seed(seed)
    T6 = [-1, 0, 18, 0, -48, 0, 32]          # Chebyshev T6, low -> high
    E = [c + mp.mpf(random.gauss(0, 0.02)) for c in T6]
    H = [c + mp.mpf(random.gauss(0, 0.02)) for c in T6]
    ev = lambda P, t: sum(c*t**k for k, c in enumerate(P))
    def mul(a, b):
        c = [mp.mpf(0)]*(len(a)+len(b)-1)
        for i, u in enumerate(a):
            for j, v in enumerate(b): c[i+j] += u*v
        return c
    Fc = [mp.mpf(0)]*37; pw = [mp.mpf(1)]
    for k in range(7):
        for i, u in enumerate(pw): Fc[i] += H[k]*u
        pw = mul(pw, E)
    Fc[1] -= 1
    roots = mp.polyroots(Fc[::-1], maxsteps=500, extraprec=500)
    real = sorted([r.real for r in roots if abs(r.imag) < mp.mpf(10)**-30])
    print("real crossings:", len(real))
    for name, pick in [("every 2nd", real[::2][:12]), ("first 12", real[:12]), ("last 12", real[-12:])]:
        J = mp.matrix(12, 14)
        for j, t in enumerate(pick):
            e = ev(E, t)
            dF = sum(k*Fc[k]*t**(k-1) for k in range(1, 37))
            dH = sum(k*H[k]*e**(k-1) for k in range(1, 7))
            for k in range(7):
                J[j, k] = -(dH*t**k)/dF; J[j, 7+k] = -(e**k)/dF
        sv = mp.svd_r(J, compute_uv=False)
        print(name, "smallest singular value (60 digits):", mp.nstr(min(sv), 5),
              "rank", sum(1 for v in sv if v > mp.mpf(10)**-40))

def partB(p, seed, out, d=6):
    n = 2*d
    import sympy as sp
    random.seed(seed)
    x = sp.symbols('x')
    while True:
        f = sp.Poly([1]+[random.randrange(p) for _ in range(n)], x, modulus=p)
        if f.is_irreducible: break
    e = sp.symbols('e1:%d' % d); h = sp.symbols('h0:%d' % (d+1))
    gens = list(e)+list(h)
    R = sp.Poly(0, x, *gens, modulus=p)
    # reduce using x-adic vectors: represent elements of K as dict power->poly in gens
    def mulK(a, b):
        c = [sp.S(0)]*(2*n-1)
        for i in range(n):
            if a[i]==0: continue
            for j in range(n):
                if b[j]==0: continue
                c[i+j] += a[i]*b[j]
        fc = [int(c_) for c_ in f.all_coeffs()]  # leading 1
        for dd in range(2*n-2, n-1, -1):
            if c[dd]==0: continue
            lead = c[dd]; c[dd]=0
            for k in range(1,n+1):
                c[dd-k] -= lead*fc[k]
        return [sp.expand(c_) for c_ in c[:n]]
    th = [sp.S(0)]*n; th[1]=sp.S(1)
    thp = [[sp.S(1)]+[sp.S(0)]*(n-1), th]
    for k in range(2,d+1): thp.append(mulK(thp[-1], th))
    eta = [thp[d][i] + sum(e[k-1]*thp[k][i] for k in range(1,d)) for i in range(n)]
    eta = [sp.expand(c) for c in eta]
    acc = [h[0]] + [sp.S(0)]*(n-1)
    pw = [sp.S(1)]+[sp.S(0)]*(n-1)
    for k in range(1,d+1):
        pw = mulK(pw, eta)
        acc = [acc[i] + h[k]*pw[i] for i in range(n)]
    acc[1] -= 1
    with open(out,'w') as fh:
        fh.write(",".join(str(g) for g in gens)+"\n"+str(p)+"\n")
        polys = [str(sp.Poly(a, *gens, modulus=p).as_expr()).replace('**','^') for a in acc]
        fh.write(",\n".join(polys)+"\n")
    print("f =", f.all_coeffs())

if __name__ == "__main__":
    if sys.argv[1]=="A": partA()
    else: partB(int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], int(sys.argv[5]) if len(sys.argv)>5 else 6)
