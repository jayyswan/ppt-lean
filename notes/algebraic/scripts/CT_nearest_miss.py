# CT_nearest_miss.py -- check of the nearest miss in Cubic-type-rows.md section 4.
# For a totally real nonic K, pick w in K (x) R with Tr w = Tr w^3 = 0 (one real cubic root),
# then f(t) = t^9 chi_w(1/t) has no t, t^3 terms, so f(t) = G(t^2, t^5) with
# G = A(x) + y B(x), deg A = 4, deg B = 2: the crossing of y^2 = x^5 with y = -A(x)/B(x).
import mpmath as mp, random
mp.mp.dps = 60
random.seed(1)
# totally real nonic: x(x^2-1)(x^2-4)(x^2-9)(x^2-16) + 1
P = mp.polyroots([1, 0, -30, 0, 273, 0, -820, 0, 576, 1], maxsteps=200, extraprec=200)
th = sorted(mp.re(r) for r in P)
assert all(abs(mp.im(r)) < mp.mpf(10)**-40 for r in P)
def elt():   # random element with rational coefficients in the power basis, then trace-zero
    c = [random.randint(-5, 5) for _ in range(9)]
    v = [sum(ci * tj**i for i, ci in enumerate(c)) for tj in th]
    m = sum(v) / 9
    return [vi - m for vi in v]
u, v = elt(), elt()
# Tr (u + l v)^3 = 0, a cubic in l
c3 = sum(b**3 for b in v); c2 = 3*sum(a*b*b for a, b in zip(u, v))
c1 = 3*sum(a*a*b for a, b in zip(u, v)); c0 = sum(a**3 for a in u)
ls = [mp.re(r) for r in mp.polyroots([c3, c2, c1, c0], extraprec=100) if abs(mp.im(r)) < 1e-40]
l = ls[0]
w = [a + l*b for a, b in zip(u, v)]
print('Tr w =', mp.nstr(sum(w), 5), ' Tr w^3 =', mp.nstr(sum(z**3 for z in w), 5))
# chi_w and f(t) = t^9 chi_w(1/t) = prod (1 - w_i t)
f = [mp.mpf(1)]
for z in w:
    f = [a - z*b for a, b in zip(f + [0], [0] + f)]   # multiply by (1 - z t), low -> high
print('coefficients of t^1, t^3:', mp.nstr(f[1], 5), mp.nstr(f[3], 5))
A = [f[0], f[2], f[4], f[6], f[8]]          # A(x) = sum A_k x^k  (t^{2k})
B = [f[5], f[7], f[9]]                      # y B(x), y = t^5   (t^{5+2k})
# crossing of y^2 = x^5 (points (t^2, t^5)) with y = -A(x)/B(x): solve A(t^2) + t^5 B(t^2) = 0
poly = [0]*10
for k, a in enumerate(A): poly[2*k] += a
for k, b in enumerate(B): poly[5 + 2*k] += b
roots = mp.polyroots(poly[::-1], maxsteps=200, extraprec=200)
real = sorted(mp.re(r) for r in roots if abs(mp.im(r)) < mp.mpf(10)**-30)
inv = sorted(1/z for z in w)
print('real crossings:', len(real), ' max |t_i - 1/w_i| =',
      mp.nstr(max(abs(a - b) for a, b in zip(real, inv)), 5))
