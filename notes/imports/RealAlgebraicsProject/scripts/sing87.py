# sing87.py: singular points of the Chebyshev moment surface M_9 = {Tr y^k = pi_k, k <= 7}
# (affine part) and of its closure in P^9.
# A point y of M_9 is singular iff the Jacobian [k y_i^(k-1)] (k <= 7) has rank < 7,
# iff y has <= 6 distinct coordinates, iff f = T_9 + a x + c (charpoly up to 2^8) has
# deg gcd(f, f') >= 3. Cases: (A) f = 256 q^2 r, q, r monic cubics (covers 2,2,2 and any
# pattern with three square factors); (B) a root of multiplicity >= 3: f''(x0) = T_9''(x0) = 0.
# Boundary: y0 = 0 gives charpoly x^9 + al x + be (trinomial): at most one double root.
import cypari, sys
pari = cypari.pari
pari.allocatemem(10**9)
x = pari('x')
T9 = pari('polchebyshev(9)')
print('T9 =', T9)
# (B) triple roots: x0 root of T9''
d2 = pari('deriv(deriv(polchebyshev(9)))')
print('T9\'\' =', pari('factor')(d2))
pari('default(realprecision, 80)')
roots = pari('polroots')(d2)
for r0 in roots:
    a = -pari('subst')(pari('deriv(polchebyshev(9))'), 'x', r0)
    c = -pari('subst')(T9, 'x', r0) - a*r0
    f = T9 + a*x + c
    rr = pari('polroots')(f)
    # count distinct roots with tolerance
    vals = [complex(z) for z in rr]
    distinct = []
    for v in vals:
        if all(abs(v - w) > 1e-12 for w in distinct): distinct.append(v)
    print('triple at x0 = %.6f: a = %.6f, c = %.6f, distinct roots = %d' % (float(pari('real')(r0)), float(pari('real')(a)), float(pari('real')(c)), len(distinct)))
# (A) f = 256 q^2 r : exact by resultants / Groebner in Singular (see sing87A.sing); here a
# PARI check of the Chebyshev candidates a = 0, c = +-1.
for c in (1, -1):
    f = T9 + c
    g = pari('gcd')(f, pari('deriv')(f))
    print('a = 0, c = %d: deg gcd(f, f\') = %d, factor(f) =' % (c, int(pari('poldegree')(g))), pari('factor')(f))
# Boundary: trinomial x^9 + al x + be: f' = 9x^8 + al; common roots
print('boundary: disc of x^9 + al*x + be =', pari('factor(poldisc(x^9 + al*x + be, x))'))
