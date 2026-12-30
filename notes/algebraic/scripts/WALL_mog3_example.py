"""One explicit 4x3 array (six honest slots, forms not Mobius-constant) for Wall-MOG3-Search.md §2.
Slots s_i = mu+1, mu+2, mu+3 (deterministic choice).  E_Z: h + s_i^2 = square; H = (h=0, w_i = s_i);
forms T_j = h((j+1)H), j=1,2,3.  Checks: every s_i^2 + T_j is a square in Q(mu) (exact, PARI), T2/T1, T3/T1
nonconstant, H of infinite order (specialisation mu=1,2 gives ellorder 0).  Prints degrees of T_j.
"""
import cypari2
pari = cypari2.Pari()
m = pari('m')
s = [m + 1, m + 2, m + 3]
Zs = [x**2 for x in s]
a, b = Zs[0] - Zs[1], Zs[0] - Zs[2]
A = 2 * a - 4 * b
E = pari.ellinit([0, A, 0, -4 * a**2, -4 * a**2 * A])
r = s[0] + s[1]; y = 2 * r * s[2]; TT = y - r**2
H = [-2 * TT, 2 * r * (2 * TT - A)]
assert pari.ellisoncurve(E, H)
T, W = [], []
for k in (2, 3, 4):
    x, Y = pari.ellmul(E, H, k)
    rr = -Y / (2 * (x + A)); t2 = -x / 2; yy = rr**2 + t2
    w = [(rr + a / rr) / 2, (rr - a / rr) / 2, yy / (2 * rr)]
    h = w[0]**2 - Zs[0]
    for i in range(3):
        assert w[i]**2 == Zs[i] + h
    T.append(h); W.append(w)
for i in range(3):
    for j in range(3):
        assert pari.issquare(s[i]**2 + T[j])
for q in (T[1] / T[0], T[2] / T[0]):
    assert pari.poldegree(pari.numerator(q), m) + pari.poldegree(pari.denominator(q), m) > 0
for mu0 in (1, 2):
    Es = pari.ellinit([pari.subst(c, m, mu0) for c in (0, A, 0, -4 * a**2, -4 * a**2 * A)])
    assert pari.ellorder(Es, [pari.subst(H[0], m, mu0), pari.subst(H[1], m, mu0)]) == 0
print('PASS  six slots +-(mu+1), +-(mu+2), +-(mu+3) honest for X^2+T_j, j=1..3; T2/T1, T3/T1 nonconstant')
for j in range(3):
    print(f'  T_{j+1} = h({j+2}H): numerator degree {pari.poldegree(pari.numerator(T[j]), m)}, '
          f'denominator degree {pari.poldegree(pari.denominator(T[j]), m)}')
print('  T_1 =', pari.factor(pari.numerator(T[0])), '/', pari.factor(pari.denominator(T[0])))
