# j-invariant of a plane cubic e(x,w)=0 through a point p0: projection from p0, binary quartic invariants.
import numpy as np
import util99 as U
def jcubic(e, p0):
    ms = np.linspace(-2, 2, 9); D = []
    for m in ms:
        # e(p0 + l*(1,m)) = c3 l^3 + c2 l^2 + c1 l + c0 (c0 = 0)
        ls = np.array([0.5, 1.0, 1.5, 2.0])
        vals = [U.ev(e, p0[0]+l, p0[1]+l*m) for l in ls]
        c = np.polyfit(ls, vals, 3)  # c3,c2,c1,c0
        D.append(c[2]**2 - 4*c[0]*c[1]*0 - 4*c[0]*c[2]*0 + 0)  # placeholder
    return None
def jcubic(e, p0):
    ms = np.linspace(-1.5, 1.5, 11); D = []
    for m in ms:
        ls = np.array([-1.0, -0.5, 0.5, 1.0])
        vals = np.array([U.ev(e, p0[0]+l, p0[1]+l*m) for l in ls])
        c3, c2, c1, c0 = np.polyfit(ls, vals, 3)
        D.append(c2**2 - 4*c3*c1)   # quadratic c3 l^2 + c2 l + c1 after dividing by l
    a, b, c, d, ee = np.polyfit(ms, D, 4)
    I = 12*a*ee - 3*b*d + c**2; J = 72*a*c*ee + 9*b*c*d - 27*a*d**2 - 27*ee*b**2 - 2*c**3
    return 1728*4*I**3/(4*I**3 - J**2), np.max(abs(np.polyval([a,b,c,d,ee], ms) - D))
if __name__ == '__main__':
    import pickle, fam99
    R = pickle.load(open('real99.pkl','rb')); rng = np.random.default_rng(1)
    for r in R:
        e = r['e'].astype(complex); g = r['g'].astype(complex)
        F = U.fibre(e, g, (r['br'][0]+r['br'][1])/2 if r['counts'][0][1]==9 else (r['br'][1]+r['br'][2])/2)
        js = [jcubic(e, F[k])[0].real for k in range(3)]
        print('j =', np.round(js, 6))
