# sub75.py -- session 75 (S75.3): cheap one-parameter subgroups on the circle torus.
# Decic egg x (x^5 - L x^3) row in torus form (S75.1): s in K with
#   (N) Im N(s + i) = 0,  (1) Im Tr zeta = 0,  (2) Im Tr zeta^2 = 0,  (3) C3(Re zeta) = 0,
# zeta = (s + i)/(s - i).  P-rational one-parameter subgroups of PGL2(P) acting on s:
#   rotation (zeta -> e^{i theta} zeta): (1), (2), (3), (N) are trig polynomials of degree 1, 2, 3, 10;
#   real scaling (s -> lam s*) and translation (s -> s* + lam).
# For random integer s* (split model) this computes, exactly over Z[i] (pure Python integers):
#   single conditions along scaling / translation, and the pairs the rotation absorbs with one more
#   direction:  {(1),(2)}: Im(conj(A1)^2 A2) = 0;  {(N),(2)}: Im(N conj(A2)^5) = 0;  {(N),(1)}: Im(N conj(A1)^10) = 0,
# as integer polynomials in lam: degree after removing lam^k and the parity lam -> -lam (scaling),
# number of positive real roots (Sturm, sympy count_roots on the integer polynomial), factor degrees mod p.
# Usage: python3 sub75.py <seed> [n] [prime] [skipbig]
import sys, random
import sympy as sp

# Gaussian-integer polynomials: list of (re, im) coefficient pairs, index = power of lam (ascending)
def gmul(a, b):
    r = [[0, 0] for _ in range(len(a) + len(b) - 1)]
    for i, (ar, ai) in enumerate(a):
        if ar == 0 and ai == 0: continue
        for j, (br, bi) in enumerate(b):
            rr = r[i + j]; rr[0] += ar * br - ai * bi; rr[1] += ar * bi + ai * br
    return [tuple(x) for x in r]

def gadd(a, b):
    n = max(len(a), len(b)); r = []
    for k in range(n):
        x = a[k] if k < len(a) else (0, 0); y = b[k] if k < len(b) else (0, 0)
        r.append((x[0] + y[0], x[1] + y[1]))
    return r

def gconj(a):
    return [(x, -y) for x, y in a]

def gpow(a, e):
    r = [(1, 0)]
    for _ in range(e): r = gmul(r, a)
    return r

def gprod(lst):
    r = [(1, 0)]
    for a in lst: r = gmul(r, a)
    return r

def impart(a):
    return [y for x, y in a]

def analyse(name, coeffs, scale_parity, pr, count=True):
    c = list(coeffs)
    while c and c[-1] == 0: c.pop()
    k0 = 0
    while c and c[0] == 0: c.pop(0); k0 += 1
    lam, mu = sp.symbols('lam mu')
    if scale_parity and all(c[k] == 0 for k in range(1, len(c), 2)):
        q = c[0::2]; var = mu; tag = f'lam^{k0} * Q(lam^2)'
    else:
        q = c; var = lam; tag = f'lam^{k0} * Q(lam)'
    P = sp.Poly(list(reversed(q)), var)
    deg = P.degree()
    if count:
        if var == mu:
            nreal = P.count_roots(0, None) if True else None
            rr = f'positive real roots of Q: {nreal}'
        else:
            rr = f'real roots: {P.count_roots()}'
    else:
        rr = 'real roots: not counted'
    fac = sp.Poly(P.as_expr(), var, modulus=pr).factor_list()[1]
    fd = sorted([f.degree() for f, m in fac for _ in range(m)], reverse=True)
    print(f'{name}: {tag}, deg Q = {deg}, {rr}, factor degrees mod {pr}: {fd[:8]}{" ..." if len(fd) > 8 else ""}', flush=True)

def main():
    seed = int(sys.argv[1]); n = int(sys.argv[2]) if len(sys.argv) > 2 else 10
    pr = int(sys.argv[3]) if len(sys.argv) > 3 else 10007
    skipbig = len(sys.argv) > 4 and sys.argv[4] == 'skipbig'
    rng = random.Random(seed)
    sv = []
    while len(sv) < n:
        v = rng.randint(-9, 9)
        if v != 0 and v not in sv: sv.append(v)
    print('s* =', sv, flush=True)
    for mode in ('scale', 'shift'):
        # s_j(lam) as a linear polynomial: scale: v*lam; shift: v + lam
        sj = [[(0, 0), (v, 0)] if mode == 'scale' else [(v, 0), (1, 0)] for v in sv]
        plus = [gadd(x, [(0, 1)]) for x in sj]; minus = [gadd(x, [(0, -1)]) for x in sj]
        Pp = gprod(plus); Pm = gprod(minus)
        a1 = [(0, 0)]; a2 = [(0, 0)]
        for j in range(n):
            a1 = gadd(a1, gmul(plus[j], gprod([minus[k] for k in range(n) if k != j])))
            a2 = gadd(a2, gmul(gpow(plus[j], 2), gprod([gpow(minus[k], 2) for k in range(n) if k != j])))
        print(f'--- along {"real scaling s = lam s*" if mode == "scale" else "translation s = s* + lam"} (n = {n})', flush=True)
        par = mode == 'scale'
        analyse('(N) Im N(s+i)', impart(Pp), par, pr)
        analyse('(1) Im Tr zeta', impart(gmul(a1, Pp)), par, pr)
        analyse('(2) Im Tr zeta^2', impart(gmul(a2, gpow(Pp, 2))), par, pr)
        analyse('{(1),(2)} by rotation: Im(conj(A1)^2 A2)', impart(gmul(gpow(gconj(a1), 2), a2)), par, pr)
        analyse('{(N),(2)} : Im(N conj(A2)^5)', impart(gmul(gmul(gpow(gconj(a2), 5), Pp), gpow(Pm, 9))), par, pr, count=not skipbig)
        if not skipbig:
            analyse('{(N),(1)} : Im(N conj(A1)^10)', impart(gmul(gmul(gpow(gconj(a1), 10), Pp), gpow(Pm, 9))), par, pr, count=False)

if __name__ == '__main__':
    main()
