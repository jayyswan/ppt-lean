# Session 99: row test. Is a real (2,2,2,3) member a one-parameter family of the Bezier x (y = x^3) row
# with the Bezier's X-part linear in t:  Phi(s,t) = Y(s,t) - (X0(s) + t X1(s))^3, X0, X1 cubic, Y of s-degree <= 3?
# s = coordinate on the pencil of lines through O (degree 3 on E); s = infinity <-> direction (cos phi, sin phi).
import numpy as np, pickle, sys
from scipy.optimize import least_squares
import util99 as U
R = pickle.load(open('real99.pkl','rb')); r = R[int(sys.argv[1])]
e = r['e']; g = r['g']
E3 = lambda d: sum(e[i,j]*d[0]**i*d[1]**j for (i,j) in U.MON if i+j == 3)
S = np.linspace(-1.3, 1.3, 14)
PAR = len(sys.argv) > 5 and sys.argv[5] == 'parallel'
bs_ = r['br']; tstar = (bs_[0]+bs_[1])/2 if r['counts'][0][1] == 9 else (bs_[1]+bs_[2])/2
FST = U.fibre(e.astype(complex), g.astype(complex), tstar).real
def Phi(o, phi):
    c, sn = np.cos(phi), np.sin(phi); rows = []
    # s-values of the totally real fibre, for an affine normalisation of s (mean 0, rms 1)
    if PAR: sk = FST @ np.array([-sn, c])
    else:
        # line o + lam*(c*s - sn, sn*s + c) through p: solve for s
        D = FST - o; sk = (c*D[:,0] + sn*D[:,1]) / (-sn*D[:,0] + c*D[:,1])
        sk = -(D[:,0]*c + D[:,1]*sn)/(D[:,0]*(-sn)*0 + 1e-300 + 0) if False else sk
    m, sd = np.mean(sk), np.std(sk) + 1e-12
    SS = m + sd*S
    for s in SS:
        if PAR:   # parallel pencil: lines {s*n + lam*m}, m = (c, sn), n = (-sn, c); o unused
            base = np.array([-sn*s, c*s]); d = np.array([c, sn])
        else:
            base = o; d = np.array([c*s - sn, sn*s + c])
        o_ = base
        lam = np.array([0.0, 0.5, 1.0, 1.5])
        ev = [U.ev(e, o_[0]+l*d[0], o_[1]+l*d[1]) for l in lam]
        cf = np.polyfit(lam, ev, 3); roots = np.roots(cf)
        v = np.array([U.ev(g, o_[0]+l*d[0], o_[1]+l*d[1]) for l in roots])
        a3 = E3(d)
        rows.append((a3**3 * np.poly(v)).real)  # [1, -s1, s2, -s3] * a3^3 -> coefficients of t^3..t^0
    rows = np.array(rows)
    return np.array([np.polyfit(S, rows[:, k], 9) for k in range(4)])  # in u = (s - m)/sd  # 4 x 10, high->low in s
def resid(p):
    o = p[:2]; phi = p[2]; X0 = p[3:7]
    P = Phi(o, phi); nrm = np.linalg.norm(np.concatenate([P[1][:6], P[2][:6], P[3][:6]]))
    a3 = P[0] ; # t^3 coefficient = a3^3, recover a3 = real cube root polynomial
    A3 = np.polyfit(S, np.cbrt(np.polyval(a3, S)), 3)
    out = []
    # t^2: -3 X0 a3^2 + Y2 = P[1]  -> high part (s^4..s^9) of P[1] + 3 X0 a3^2 must vanish
    out.append((P[1] + 3*np.polymul(X0, np.polymul(A3, A3)))[:6])
    out.append((P[2] - 3*np.polymul(np.polymul(X0, X0), A3))[:6])
    out.append((P[3] + np.polymul(np.polymul(X0, X0), X0))[:6])
    return np.concatenate(out)/nrm
rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 0)
best = []
for k in range(int(sys.argv[3]) if len(sys.argv) > 3 else 40):
    p0 = np.concatenate([rng.normal(size=2)*2, [rng.uniform(0, np.pi)], rng.normal(size=4)])
    try:
        res = least_squares(resid, p0, method='lm', max_nfev=3000)
    except Exception as ex:
        continue
    best.append((np.linalg.norm(res.fun), res.x))
best.sort(key=lambda b: b[0])
print('member', sys.argv[1], 'min relative residual', [float('%.3g' % b[0]) for b in best[:6]])
print('  best frame (O, phi):', np.round(best[0][1][:3], 4))
# control: planted solution of the same shape must give ~0
if len(sys.argv) > 4 and sys.argv[4] == 'control':
    # planted: a Phi of exactly the row shape (frame-independent), fitted by the same residual
    X0p = rng.normal(size=4); X1p = rng.normal(size=4); Yp = [rng.normal(size=4) for _ in range(4)]
    def Phi_pl(o, phi):
        X = lambda t: np.polyadd(X0p, t*X1p)
        cols = []
        for t in [0., 1., 2., 3.]:
            Xt = X(t); cols.append(np.polyadd(np.polyval(np.array(Yp), t) if False else sum(Yp[k]*t**(3-k) for k in range(4)), -np.polymul(np.polymul(Xt, Xt), Xt)))
        V = np.array([[t**3, t**2, t, 1] for t in [0., 1., 2., 3.]]); C = np.linalg.solve(V, np.array([np.pad(c, (10-len(c), 0)) for c in cols]))
        return C
    Phi = Phi_pl; best = []
    for k in range(5):
        p0 = np.concatenate([rng.normal(size=2), [0.3], rng.normal(size=4)])
        res = least_squares(resid, p0, method='lm', max_nfev=3000); best.append(np.linalg.norm(res.fun))
    print('control (planted row-shaped Phi): min relative residual %.3g' % min(best))
