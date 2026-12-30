# wt76.py (session 76): exact structure of the egg locus E_A for a degree-10 algebra A.
# (1) the torus conditions Im chi(i), Re chi'(i), Im chi''(i) span the same forms as Od(-1), Od'(-1), Od''(-1)
#     (chi_s(x) = Ev(x^2) + x*Od(x^2)), i.e. E_A = {s : (y+1)^3 | Od_s(y)};
# (2) triangular basis with top degrees 5, 7, 9 and the tangent cone at s = 0 (lowest degrees 1, 3, 5 -> W_A);
# (3) planted numerical check: roots of Ev(x^2) + x(x^2+1)^3(alpha x^2 + beta) satisfy N zeta = 1, Im Tr zeta = Im Tr zeta^2 = 0.
import sympy as sp, random, mpmath as mp
x, y = sp.symbols('x y')
a = sp.symbols('a1:11', real=True)
chi = x**10 + sum(a[k-1]*x**(10-k) for k in range(1, 11))
I = sp.I
f0 = sp.im(sp.expand(chi.subs(x, I)))
f1 = sp.re(sp.expand(sp.diff(chi, x).subs(x, I)))
f2 = sp.im(sp.expand(sp.diff(chi, x, 2).subs(x, I)))
Od = a[0]*y**4 + a[2]*y**3 + a[4]*y**2 + a[6]*y + a[8]
g0 = Od.subs(y, -1); g1 = sp.diff(Od, y).subs(y, -1); g2 = sp.diff(Od, y, 2).subs(y, -1)/2
def vec(f): return [sp.expand(f).coeff(a[k]) for k in range(10)]
M1 = sp.Matrix([vec(f) for f in (f0, f1, f2)]); M2 = sp.Matrix([vec(f) for f in (g0, g1, g2)])
print('torus forms:', [sp.expand(f) for f in (f0, f1, f2)])
print('rank torus', M1.rank(), ' rank Od', M2.rank(), ' rank joint', M1.col_join(M2).rank())
# triangular basis: top degree (largest k with a_k) and lowest degree
odd = [a[0], a[2], a[4], a[6], a[8]]
B = sp.Matrix([[sp.expand(g).coeff(v) for v in odd] for v in [0] for g in (g0, g1, g2)])
top = B.rref()  # reduce from the right: reverse column order
Br = sp.Matrix([[row[j] for j in reversed(range(5))] for row in B.tolist()]).rref()[0]
print('basis with top degrees 9,7,5 (columns a9,a7,a5,a3,a1):'); sp.pprint(Br)
Bl = B.rref()[0]
print('basis with lowest degrees 1,3,5 (columns a1,a3,a5,a7,a9):'); sp.pprint(Bl)
# (3) planted numerical check
mp.mp.dps = 40
random.seed(int(__import__('sys').argv[1]) if len(__import__('sys').argv) > 1 else 1)
for trial in range(4):
    ev = [1] + [random.randint(-20, 20) for _ in range(5)]
    al, be = random.randint(-5, 5), random.randint(-5, 5)
    Ev = sum(ev[k]*y**(5-k) for k in range(6))
    P = sp.expand(Ev.subs(y, x**2) + x*(x**2+1)**3*(al*x**2+be))
    cs = [int(c) for c in sp.Poly(P, x).all_coeffs()]
    roots = mp.polyroots(cs, maxsteps=200, extraprec=200)
    z = [(r + 1j)/(r - 1j) for r in roots]
    N = mp.fprod(z); t1 = mp.fsum(z); t2 = mp.fsum([w**2 for w in z]); t3 = mp.fsum([w**3 for w in z])
    nreal = sum(1 for r in roots if abs(mp.im(r)) < mp.mpf(10)**-30)
    print(f'trial {trial}: r = {nreal}, |N-1| = {mp.nstr(abs(N-1),3)}, |Im Tr z| = {mp.nstr(abs(mp.im(t1)),3)}, |Im Tr z^2| = {mp.nstr(abs(mp.im(t2)),3)}, |Im Tr z^3| = {mp.nstr(abs(mp.im(t3)),3)} (generic, nonzero)')
