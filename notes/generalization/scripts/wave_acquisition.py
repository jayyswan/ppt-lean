"""Exact Wave norm, coefficient inverse, and critical-square tests.

Run with assertions enabled. Uses python-flint and SymPy.
"""
from math import comb
from pathlib import Path
import sys

import sympy as sp
from flint import fmpq, fmpq_mpoly_ctx, fmpq_poly, nmod_poly

sys.path.insert(0, str(Path(__file__).resolve().parents[2]/"beyond-octics"/"scripts"))
from odd_traces import forms, macaulay, rref

X = fmpq_poly([0, 1])
R = fmpq_mpoly_ctx.get(("z", "h"))
z, h = R.gens()


def norm(center, gap, alpha, beta, L, c, b, D):
    q = alpha + beta * (X-center)**2
    r = X-center-gap
    U, V = (q-c)**2, L * (q*q+1)
    H = (1-L)*beta**2
    # First square in the distance, then multiply conjugate sheets.
    raw = ((r*r-D)*(U+V)+b*r*r)**2-4*(r*r-D)**2*U*V
    assert raw == (r*r-D)**2*(U-V)**2 + 2*b*r*r*(r*r-D)*(U+V)+b*b*r**4
    return raw/(H*H) if H else raw


def jets(N):
    """Laurent expansion of the monic square root down through u^-1."""
    S = {6: 1+z*0}
    for j in range(5, -2, -1):
        S[j] = (N[6+j]-sum(S[k]*S[6+j-k] for k in range(j+1, 6)))/2
    a = S[5]
    P = S[2]*a*a-S[4]*S[3]*a+S[3]**2-S[1]*a
    return P, S


def shift(f):
    return [sum(comb(j,i)*z**(j-i)*f[j] for j in range(i,f.degree()+1))
            for i in range(f.degree()+1)]


def contact(N, S, gap):
    """Clear both contact equations at the hidden vertical line."""
    a = S[5]
    assert a == -2*gap
    d = S[3]+a*(gap*gap-S[4])            # a D
    m = gap*gap*S[1]+S[-1]-a*S[0]       # a DB
    n = sum(N[j]*gap**j for j in range(13))
    t = sum(j*N[j]*gap**(j-1) for j in range(1,13))
    ratio = 2*gap*(gap*gap-S[4])*S[3]-S[3]**2  # 2 a D A gap
    W = m+d*gap**4+gap*ratio/2
    V = 4*gap**3*d+ratio
    return a*a*n-W*W, a*a*t-2*W*V


def eliminate(f):
    """Return joint necessary condition for the unknown gap in degree 11."""
    assert f.degree() == 11 and f[11] == 1
    g = shift(f)
    tau = 12*z+4*h+f[10]
    N = [g[j-1] if j else 0 for j in range(13)]
    for j in range(12):
        N[j] += (z-tau)*g[j]
    P, S = jets(N)
    assert P.degrees()[0] == 6 and P.to_dict()[6,0] == 48400
    A, B = contact(N,S,h)
    C, E = P.resultant(A, 0), P.resultant(B, 0)
    G = C.gcd(E)
    assert G and not G.degrees()[0] and G.subs({1:0}) != 0
    assert C.degrees() == (0,84) and E.degrees() == (0,78)
    assert S[3].subs({1:0}).gcd(S[1].subs({1:0})).is_constant()
    print("elimination", C.degrees(), E.degrees(), "gap gcd", G, flush=True)
    return G, P, A, B


def restore(N, center):
    """At a rational center recover the entire real presentation by jets."""
    u = X
    f = N(X+center)
    P, s = jets(shift(N))
    assert P.degrees()[0] == 6 and P.to_dict()[6,0] == -896 and P(center,0) == 0
    s = {j:p(center,0) for j,p in s.items()}
    a = s[5]
    gap = -a/2
    A = s[3]/a
    D = A+gap**2-s[4]
    B = (gap*gap*s[1]/a+s[-1]/a-s[0])/D
    T = (u-gap)**2
    F = u**4+A*u*u+B
    k = (f % (T-D))/(D*D)
    assert k.degree() == 0 and D>0
    G, rem = divmod(f-(T-D)**2*F**2-k*T**2, 2*T*(T-D))
    assert not rem and G.degree()==4 and G[3]==G[1]==0
    disc = ((G[2]+X*A)**2-4*(G[4]+X)*(G[0]+X*B))%(X**2-k)
    assert disc.degree()==1
    w = -disc[0]/disc[1]
    assert w*w==k[0]
    U,V = G+w*F, G-w*F
    assert U[2]**2 == 4*U[4]*U[0] and V[2]**2 < 4*V[4]*V[0]
    ratio = V[2]/(2*V[4])
    beta = -(1/(V[0]/V[4]-ratio**2)).sqrt()
    alpha = ratio*beta
    c = alpha-beta*U[2]/(2*U[4])
    L = V[4]/U[4]
    b = w*(1-L)*beta**2
    out = (center,gap,alpha,beta,L,c,b,D)
    assert norm(*out)==N
    print("recovered",*[str(x) for x in out])
    return out


def critical(n):
    x = sp.Symbol("x")
    a = sp.Poly(sp.diff(sp.legendre(n,x),x),x).monic()
    return fmpq_poly([fmpq(str(a.nth(2*j+int(n%2==0)))) for j in range(12)])


def verify(f, checks):
    p = 1000003
    assert f.gcd(f.derivative()).degree() == 0
    print("input support", [j for j in range(f.degree(),-1,-1) if f[j]])
    for prime, pattern in checks:
        assert f.denom()%prime != 0
        g = nmod_poly([int(a)%prime for a in f.numer().coeffs()],prime)
        assert g.degree()==f.degree() and g.gcd(g.derivative()).degree()==0
        actual = sorted(v.degree() for v,e in g.factor()[1])
        assert pattern==actual
        print(prime, actual)
    coeff = [int(c)%p*pow(int(f.denom()),-1,p)%p
             for c in reversed(f.numer().coeffs())]
    rank = len(rref(macaulay(forms(coeff),13),p)[1])
    assert rank==105
    print("unpadded cubic rank",rank)


def replay(b):
    params = tuple(map(fmpq,[2,"1/10",10,-10,"81/100","19/20",b,"9/4"]))
    N = norm(*params)
    assert N.degree()==12 and all(N[j] for j in range(13))
    if b=="1/225":
        f,rem = divmod(N,X-3)
        assert not rem
        verify(f,[(71,[11]),(211,[11]),(83,[1,10]),(29,[2,9])])
        G,P,A,B = eliminate(f)
        assert G==h-params[1]
        gap = -G(0,0)
        Z = P.subs({1:gap}).gcd(A.subs({1:gap})).gcd(B.subs({1:gap}))
        assert Z==z-2
        center = -Z(0,0)
        spare = 12*center+4*gap+f[10]
        assert (X-spare)*f==N
    else:
        verify(N,[(79,[12]),(127,[12]),(97,[1,11]),(67,[2,3,7])])
        coeff = shift(N)
        P,S = jets(coeff)
        A,B = contact(coeff,S,-S[5]/2)
        linear = P.gcd(A).gcd(B)
        print("degree 12 center gcd",linear)
        assert linear == z-2
        center = -linear(0,0)
    assert restore(N,center)==params
    # Isolate all crossings by one common list of rational separators.
    cuts = [5000,6005,8000,10000,15000,19300,20100,20650,25000,29980,31000,35998,36500]
    values = [N(fmpq(j,10000)) for j in cuts]
    assert all(v*w<0 for v,w in zip(values,values[1:]))
    a,delta,alpha,beta,L,c,b,D = params
    assert (abs(delta)+D.sqrt())**2 < -3*alpha/beta
    # Total variation of g is 4|alpha|w/(3 sqrt(3)).
    assert L*16/27 > fmpq(9,25)
    print("12 disjoint sign brackets, all inside guide")


def control():
    v = tuple(map(fmpq,[2,"1/10",10,-10,0,"3/4","1/9","9/4"]))
    assert norm(*v).sqrt()**2 == norm(*v)
    assert norm(*v[:4],fmpq(1),*v[5:]).degree()==8
    t,w,d,e = sp.symbols("t w d e")
    y = d + 3*t*(1-t)*(2*t-1)*e*10*d/3
    assert sp.expand(sp.diff(y,t)-5*e*d*(1-3*(2*t-1)**2)) == 0
    m,c,b = sp.symbols("m c b")
    Q = (m-c)**2+b
    for a,f in [(m-c,1),(c*(m-c)-b,m)]:
        assert sp.expand(sp.diff(a,m)*Q-a*sp.diff(Q,m)/2-f*b)==0
    print("guide, both offset derivatives and exceptional norms passed")


def two_layers():
    # First norm over the independent signs at fixed m. Keep p and
    # the two weights independent until after taking the derivatives.
    x, y, p, u, v = sp.symbols("x y p u v")
    q = 10-10*(x-2)**2
    L = sp.Rational(81,100)
    c, b = [sp.Rational(19,20),sp.Rational(-1,4)], [sp.Rational(1,200),sp.Rational(1,3)]
    i,j = [(q+y-a)**2 for a in c]
    A,B = i+b[0], j+b[1]
    Z = ((x-p)**2*A*B-u*u*i*B-v*v*j*A)**2-4*u*u*v*v*i*j*A*B
    data = {p:sp.Rational(21,10),u:sp.Rational(3,2),v:sp.Rational(1,10)}
    def pol(a):
        return fmpq_poly([fmpq(str(r)) for r in reversed(sp.Poly(a,x).all_coeffs())])
    square = pol(L*(1+q*q))

    def split(a):
        terms = sp.Poly(a.subs(data),y).all_coeffs()[::-1]
        return [sum(pol(terms[j])*square**(j//2) for j in range(k,len(terms),2))
                for k in (0,1)]

    a,t = split(Z)
    N = a*a-square*t*t
    assert N.degree()==40 and N.gcd(N.derivative()).degree()==0
    assert N.leading_coefficient()==19**8
    def partial(s):
        e,g = split(sp.diff(Z,s))
        return 2*(a*e-square*t*g)
    def inv(g):
        one,r,_ = g.xgcd(N)
        assert one==1
        return r
    Pder = partial(p)
    W = inv(Pder)
    e = [partial(s)*W%N for s in (u,v)]
    q = pol(q)
    c,b = [[fmpq(str(r)) for r in seq] for seq in (c,b)]
    T = b[0]*e[0]**2*inv(1-e[0]**2)%N
    recovered = (T-(q-c[0])**2-square)*inv(2*(q-c[0]))%N
    assert (recovered*recovered-square)%N==0
    for center,j,r in zip(c,b,e):
        m = q+recovered-center
        rho = m*inv(r)%N
        assert (rho**2-m*m-j)%N==0
    assert (X-fmpq(21,10)-fmpq(3,2)*e[0]-fmpq(1,10)*e[1])%N==0
    assert (N*N).gcd(2*N*Pder).degree()==N.degree()
    assert fmpq(17,10)**2 < 3
    print("depth two",N.degree(),"first radical and both signed witnesses recovered",
          "support",[j for j in range(41) if N[j]])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    control()
    two_layers()
    replay("1/200")
    replay("1/225")
    for n in (23,24):
        print("critical", n)
        G,*_ = eliminate(critical(n))
        assert G.is_constant()
