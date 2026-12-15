"""N5TC_formulas.py -- numerical checks of two closed forms in Nonic-five-twisted-cubic.md.
(1) Residue/Waring form: for h^3 f'(g) q(g) = 1 and p of degree <= 3,
      T(h^3 p(g)^3) = - sum_{q(rho)=0} p(rho)^3 / (q'(rho) f(rho)).
(2) Multiplier: with u in V4, 81 T(u^3) = T(u)^3, u0 = u - T(u)/9, every w = s u0 + m (m in M)
      satisfies p3(w) = -(T(u)/3) s p2(w).
(3) Moebius normal form: g -> 1/g style change sends the roots of q to 0, infinity; check that
      h' = h (g - r2)^3 / const realises h'^3 g' f'(g') = const for g' = (g - r1)/(g - r2).
[numerical, numpy]"""
import numpy as np
rng = np.random.default_rng(2); n = 9
g = rng.normal(size=n) + 1j*rng.normal(size=n)
fp = np.array([np.prod([g[i]-g[j] for j in range(n) if j != i]) for i in range(n)])
f = lambda x: np.prod(x - g)
qc = rng.normal(size=3) + 1j*rng.normal(size=3)          # q(X) = qc0 + qc1 X + qc2 X^2
q = lambda x: qc[0] + qc[1]*x + qc[2]*x**2
qd = lambda x: qc[1] + 2*qc[2]*x
h = (1/(fp*q(g)))**(1/3)                                   # any cube root per coordinate
rho = np.roots(qc[::-1])
for trial in range(3):
    pc = rng.normal(size=4) + 1j*rng.normal(size=4)
    p = lambda x: pc[0] + pc[1]*x + pc[2]*x**2 + pc[3]*x**3
    lhs = np.sum(h**3 * p(g)**3)
    rhs = -sum(p(r)**3/(qd(r)*f(r)) for r in rho)
    print("(1) residue form, rel. error:", abs(lhs-rhs)/abs(lhs))
# (2) on an actual solution t of the system (reuse N5TC_check's Newton quickly)
import importlib.util, sys
sys.argv = ["x"]
from numpy.linalg import solve, norm
def Fs(t, pat): return np.array([np.sum(t**2*g**k/fp) for k in range(2)] + [np.sum(t**3*g**k/fp**2) for k in range(6)] + [pat@t-1])
def Js(t, pat): return np.array([2*t*g**k/fp for k in range(2)] + [3*t**2*g**k/fp**2 for k in range(6)] + [pat])
for trial in range(200):
    pat = rng.normal(size=n)+1j*rng.normal(size=n); t = rng.normal(size=n)+1j*rng.normal(size=n); t/= pat@t
    for it in range(100):
        d = solve(Js(t,pat), -Fs(t,pat)); t = t + d
        if norm(d) < 1e-14*norm(t): break
    if norm(Fs(t,pat)) < 1e-11 and np.min(abs(t)) > 1e-6*np.max(abs(t)): break
h = 1/t; V4 = [h*g**j for j in range(4)]; qv = t**3/fp; M = [h*qv, h*qv*g]
T = np.sum
R = [V4[0], V4[1]]
cub = lambda a, b: 81*T((a*R[0]+b*R[1])**3) - T(a*R[0]+b*R[1])**3
A = np.array([[a**3, a**2*b, a*b**2, b**3] for a, b in [(1,0),(0,1),(1,1),(1,-1)]], dtype=complex)
co = solve(A, np.array([cub(a,b) for a,b in [(1,0),(0,1),(1,1),(1,-1)]]))
lam = np.roots(co)[0]; u = lam*R[0] + R[1]; u0 = u - T(u)/9
errs = []
for k in range(5):
    s = rng.normal()+1j*rng.normal(); m = (rng.normal()+1j*rng.normal())*M[0] + (rng.normal()+1j*rng.normal())*M[1]
    w = s*u0 + m
    errs.append(abs(T(w**3) + T(u)/3*s*T(w**2))/abs(T(w**3)))
print("(2) p3(w) = -(T(u)/3) s p2(w), max rel. error:", max(errs))
# (3) Moebius normal form: g' = (g - r1)/(g - r2) where r1, r2 roots of q
r1, r2 = rho
gq = (g - r1)/(g - r2)
fpq = np.array([np.prod([gq[i]-gq[j] for j in range(n) if j != i]) for i in range(n)])
hq = 1/t * (g - r2)**3
val = hq**3 * gq * fpq
print("(3) h'^3 g' f'(g') constant? spread/mean:", np.std(val)/abs(np.mean(val)))
print("    T(h' g'), T(h' g'^2) relative:", abs(T(hq*gq))/np.max(abs(hq*gq)), abs(T(hq*gq**2))/np.max(abs(hq*gq**2)))
# (3') corrected: use the roots of the q belonging to this t
Vd = np.vander(g, n, increasing=True)
qcoef = solve(Vd, qv)[:3]
print("    q from t has degree <= 2 (rel. size of higher coeffs):", np.max(abs(solve(Vd, qv)[3:]))/np.max(abs(qcoef)))
r1, r2 = np.roots(qcoef[::-1])
gq = (g - r1)/(g - r2)
fpq = np.array([np.prod([gq[i]-gq[j] for j in range(n) if j != i]) for i in range(n)])
hq = 1/t * (g - r2)**3
val = hq**3 * gq * fpq
print("(3') h'^3 g' f'(g') constant? spread/mean:", np.std(val)/abs(np.mean(val)))
print("     T(h' g'), T(h' g'^2) relative:", abs(T(hq*gq))/np.max(abs(hq*gq)), abs(T(hq*gq**2))/np.max(abs(hq*gq**2)))
