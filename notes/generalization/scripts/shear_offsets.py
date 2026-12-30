"""Exact sign norm and gradient, without splitting the input."""
import sympy as s
from legendre_shears import critical, c
from itertools import product

u = s.Symbol('u')


def signed_form(d):
    z = s.symbols('z:'+str(d))
    q = s.Poly(1,*z)
    for signs in product([-1,1],repeat=d-1):
        q *= s.Poly(z[0]+sum(x*v for x,v in zip(z[1:],signs)),*z)
    assert all(all(k%2==0 for k in m) for m in q.monoms())
    halves = {tuple(k//2 for k in m):v for m,v in q.terms()}
    A = s.Poly.from_dict(halves,z).as_expr()
    H,rem,es = s.symmetrize(A,*z,formal=True)
    assert rem==0
    return H,[e for e,v in es]


def check(f,a,H,es):
    d = f.degree()
    X = s.zeros(d)
    for j in range(d-1):
        X[j+1,j] = 1
    X[:,d-1] = -s.Matrix(f.all_coeffs()[:0:-1])
    I = s.eye(d)
    p = (X-a*I)**-2
    W = I+u*p
    assert d==5
    def centered(V):
        return V-I*V.trace()/d
    D = centered(X)
    C = centered(-(X-s.Rational(2,5)*I)**-2)
    C -= D*((C*p).trace()-s.Rational(1,100))/(D*p).trace()
    assert C.trace()==0 and (C*p).trace()>0
    J = (C**2*W).applyfunc(s.expand)
    e = [s.S.One]+[(-1)**j*t for j,t in enumerate(J.charpoly().all_coeffs()[1:],1)]
    subs = dict(zip(es,e[1:]))
    N = s.Poly(H.xreplace(subs),u,domain=s.QQ)
    assert N.degree()==8 and N.eval(0)==0 and s.gcd(N,N.diff()).degree()==0
    R = N.exquo(s.Poly(u,u,domain=s.QQ)).monic()
    print('[exact] center',a,'degree',R.degree(),'real',R.count_roots(),'positive',R.count_roots(0,s.oo))
    assert R.count_roots()==R.count_roots(0,s.oo)==1
    def red(M):
        return M.applyfunc(lambda t:s.Poly(t,u,domain=s.QQ).rem(R).as_expr())
    # Gradient of the symmetric form with respect to the d slot weights.
    g = s.zeros(d)
    B = I
    for j,h in enumerate(es,1):
        g = red(g+B*s.diff(H,h).xreplace(subs))
        B = red(e[j]*I-J*B)
    g = red(2*C*W*g)
    assert red(C*g).trace().expand()==0
    # A scalar square factor in the parameter algebra.
    Y = red((X-a*I)*g)
    A = red(Y*Y)
    Q = (X-a*I)**2+u*I
    lam = s.cancel(A[2,0]/Q[2,0])
    assert red(A-Q*lam)==s.zeros(d)
    assert s.gcd(R,s.Poly(lam,u,domain=s.QQ)).degree()==0
    print('[exact] recovered square at all seven parameters')


if __name__=='__main__':
    poly = critical(11)
    form,syms = signed_form(poly.degree())
    print('[exact] degree-five sign form',form)
    for a in [-1,-2,-3]:
        check(poly,a,form,syms)
