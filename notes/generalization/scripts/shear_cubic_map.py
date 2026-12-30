"""Cubic rational circle maps on the two critical square inputs."""
import sys
import numpy as np
from flint import arb, acb, arb_mat, ctx
from legendre_shears import critical, sp


SEEDS = {
    23:[-0.11283264131162814,-0.2433083606626643,0.7295066073021031,
        -0.035546313517631246,-0.24427579498000362,-0.05966290254634624],
    24:[-0.10543574744756945,-1.609007905215052,0.29798579727844887,
        -0.3574346837451766,0.3382675348242498,2.13964664661853]
}


def slots(n):
    h = critical(n)
    intervals = h.intervals(eps=sp.Rational(1,10**51))
    assert len(intervals)==11
    out = []
    for (a,b),d in intervals:
        assert 0<a<b<1 and d==1 and h.eval(a)*h.eval(b)<0
        assert (b-a)*10**49<1
        out.append((2*arb(int(a.p))/int(a.q)-1).mid())
    return out


def evaluate(x,v):
    z,S = [],[]
    for t in x:
        q = t**3+sum(acb(v[l],v[l+3])*t**l for l in range(3))
        assert abs(q)>0
        z.append(q/q.conjugate())
        a = [t**l/q for l in range(3)]
        S.append([u.imag for u in a]+[u.real for u in a])
    t = [sum(u**k for u in z) for k in (1,3,5)]
    J = [[acb(0,2*k)*sum(u**k*r[j] for u,r in zip(z,S)) for j in range(6)]
         for k in (1,3,5)]
    g = arb_mat([[u.real] for u in t]+[[u.imag] for u in t])
    H = arb_mat([[u.real for u in row] for row in J]+[[u.imag for u in row] for row in J])
    return g,H,z


def check(n,slot_exp,rad_exp):
    ctx.prec = 220
    x = slots(n)
    v = [arb(a) for a in SEEDS[n]]
    for _ in range(4):
        g,J,_ = evaluate(x,v)
        step = J.inv()*g
        v = [(a-step[i,0]).mid() for i,a in enumerate(v)]
    u = [a+arb(0,arb(2)**(-slot_exp)) for a in x]
    rad = arb(2)**(-rad_exp)
    box = [a+arb(0,rad) for a in v]
    g = evaluate(u,v)[0]
    J = evaluate(u,box)[1]
    A = evaluate(x,v)[1].inv()
    delta = A*g
    I = arb_mat([[int(i==j) for i in range(6)] for j in range(6)])
    R = I-A*J
    eta = max(abs(delta[i,0]).upper() for i in range(6))
    L = max(sum(abs(R[i,j]) for j in range(6)).upper() for i in range(6))
    print('n',n,'slot exponent',slot_exp,'radius exponent',rad_exp,
          'residual/r',float(eta/rad),'L',float(L))
    assert eta<rad/2 and L<arb(1)/2
    # The actual zero lies in the image of the contraction.
    small = [a+arb(0,(eta+L*rad).upper()) for a in v]
    z = evaluate(u,small)[2]
    s = sum(w**7 for w in z)
    assert abs(s)>0 and abs(s.imag)>0
    for j in range(7):
        theta = ((2*j+arb(1)/2)*arb.pi()-s.arg())/7
        alpha = acb(0,theta).exp()
        roots = [(alpha*w).real for w in z]
        assert all(abs(t-r)>0 for i,t in enumerate(roots) for r in roots[:i])
        e = [arb(1)]
        for t in roots:
            e = [a+t*b for a,b in zip(e+[arb(0)],[arb(0)]+e)]
        assert all((0 in a)==(i in (1,3,5,7)) for i,a in enumerate(e))
    print('[interval] seven directions, all distinct slots per direction, support 12 10 8 6 4 3 2 1')


def discover(n):
    rng = np.random.default_rng(735+n)
    z = np.polynomial.legendre.Legendre.basis(n).deriv().roots()[-11:]
    x = 2*z*z-1
    M = x[:,None]**np.arange(3)[None,:]
    j = np.array([1,3,5])
    def fun(v):
        q = x**3+M@(v[:3]+1j*v[3:])
        w = (q/q.conj())[None,:]**j[:,None]
        A = M/q[:,None]
        der = (2j*j[:,None]*w)@np.column_stack((A.imag,A.real))
        y = w.sum(axis=1)
        return np.r_[y.real,y.imag],np.vstack((der.real,der.imag))
    for k in range(500):
        s = np.sort(rng.uniform(-1.2,1.2,size=3))
        a = np.poly(s+1j*rng.uniform(-0.7,0.7,size=3))[:0:-1]
        v = np.r_[a.real,a.imag]
        for _ in range(50):
            y,J = fun(v)
            score = np.linalg.norm(y)
            if score<1e-11:
                print('solution',n,k,'condition',np.linalg.cond(J),v.tolist(),flush=True)
                return
            if np.linalg.cond(J)>1e9:
                break
            d = np.linalg.solve(J,y)
            for i in range(10):
                u = v-d*2.**-i
                if np.linalg.norm(fun(u)[0])<score:
                    v = u
                    break
            else:
                break
    raise ValueError(n)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    for n in (23,24):
        if '--search' in sys.argv:
            discover(n)
        check(n,37,22)
