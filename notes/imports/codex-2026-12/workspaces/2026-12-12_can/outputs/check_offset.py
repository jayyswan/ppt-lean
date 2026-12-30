"""Exact checks for offset-nonics.md. Python 3 and SymPy, no external data."""
from sympy import (Matrix, Poly, binomial, cancel, degree, diff, expand, factorial,
                   resultant, subresultants, symbols)

t, s, r, c, h, z = symbols("t s r c h z")
A, B, C, D, E, b, v = symbols("A B C D E b v")


def need(ok):
    if not ok:
        raise ArithmeticError("certificate failed")


def identities():
    a = (s-3*r)*(s+r)+3*c
    q = A*(s*(s+r)+c)+(B+r*A)*(s+r)
    odd = Poly(a*q, s)
    need(odd.all_coeffs() == list(map(expand, [
        A, B, 4*A*c-6*A*r*r-B*r, 4*A*c*r-8*A*r**3+3*B*c-5*B*r*r,
        3*A*(c*c-r**4)+3*B*r*(c-r*r)])))
    R = (z-r)*(z-4*r+3*c/z)**2
    need(cancel(R - R.subs(z, c/z) - (z-c/z)**3) == 0)
    cc = (C+6*A*r**2+B*r)/(4*A)
    j = cancel(4*A*(odd.nth(1).subs(c, cc)-D))
    k = cancel(16*A*(odd.nth(0).subs(c, cc)-E))
    S = Poly(cancel(resultant(j, k, r)/(-16384*A**8)), A,B,C,D,E)
    need(S.total_degree()==6 and all(sum(mon)==6 for mon in S.monoms()))
    need(S.coeff_monomial(C**6)==-972)
    sub = {A:1,B:b,C:2*v/3,D:b*v,E:v*v}
    common = 3*b*r+6*r*r-2*v
    need(expand(3*j.subs(sub)+(4*r-3*b)*common)==0)
    need(expand(3*k.subs(sub)-common*(15*b*r+30*r*r+22*v))==0)
    print("Offset identities, sextic and exceptional pencil verified.")
    return S


def example(S):
    d = 1+t*t
    X = t*((t*t-3)*d+3*c)
    Y = t*t*d+c
    N = (X+50*(Y-7*d))*(X+40*(Y-10*d))+X*d
    f = Poly(t**9+90*t**8+1996*t**7-839*t**6-29942*t**5+3899*t**4
             +113892*t**3-18095*t**2-53271*t+4077,t)
    n = N.subs(c,10).expand()
    need(expand(t*f.as_expr()-n)==0)
    need(f.count_roots()==9 and f.nth(0)!=0)
    for p, desired in [(7,[2,7]), (11,[9]), (23,[1,8])]:
        need(f.discriminant()%p!=0)
        need(sorted(g.degree() for g,m in f.set_modulus(p).factor_list()[1]
                    for _ in range(m))==desired)
    entries = [f.nth(i-1)-h*f.nth(i) for i in [9,7,5,3,1]]
    aux = Poly(S.as_expr().subs(dict(zip([A,B,C,D,E],entries))), h)
    need(aux.degree()==6 and aux.eval(0)==0 and aux.diff().eval(0)!=0)
    delta = Poly(Poly(f.as_expr()+h*((t*t-3)*d+30)*d,t).discriminant(),h)
    need(delta.degree()==14 and delta.is_sqf)
    vec = [H.subs(c,10) for H in [X**2,X*Y,Y**2,X*d,Y*d,d**2,N.diff(c)]]
    vec += [n.diff(t),t*n.diff(t),t*t*n.diff(t)-10*t*n,f.as_expr()]
    det = Matrix([[Poly(H,t).nth(i) for i in range(11)] for H in vec]).det()
    need(det==8941856672986214552640000)
    print("Nine real roots, S9, sextic, squarefree discriminant pencil, rank verified.")
    return f


def moments(f):
    g = f.as_expr().subs(t,z)
    raw = [9]
    for j in range(1,7):
        raw.append(expand(sum((-1)**(k-1)*diff(g,z,k)/factorial(k)*g**(k-1)
                              *(k if k==j else raw[j-k]) for k in range(1,j+1))))
    return [Poly(sum(binomial(j,k)*(-raw[1])**(j-k)*9**k*raw[k]
                     for k in range(j+1)),z) for j in range(7)]


def exclude_projective_B5(f):
    p = moments(f)
    need(all(p[j].degree()<=7*j for j in range(7)))
    cub = p[3].as_expr()+3*p[2].as_expr()*h-720*h**3
    quin = (p[5].as_expr()+5*p[4].as_expr()*h+10*p[3].as_expr()*h**2
            +10*p[2].as_expr()*h**3-59040*h**5)
    seq = subresultants(quin,cub,h)
    need([degree(g,h) for g in seq]==[5,3,2,1,0])
    R = Poly(seq[-1],z)
    need(R.degree()==105 and R.LC()%31!=0)
    g = Poly(f.as_expr().subs(t,z),z)
    L = R.exquo(g**3)
    M = L.set_modulus(31)
    need(M.degree()==78 and M.is_sqf and M.gcd(g.set_modulus(31)).degree()==0)
    aa,bb = [Poly(u,z,modulus=31) for u in Poly(seq[-2],h).all_coeffs()]
    need(aa.gcd(M).degree()==0)
    y = -(bb*aa.invert(M)).rem(M)

    def power(j):
        a = Poly(0,z,modulus=31)
        for k in range(j+1):
            d = p[k].set_modulus(31).mul_ground(int(binomial(j,k)))
            a = (a*y+d).rem(M)
        return (a+y.mul_ground(-9)**j).rem(M)

    need(power(3).is_zero and power(5).is_zero)
    m,n,q = map(power,[2,4,6])
    den = (m*m-n.mul_ground(10)).rem(M)
    num = (m**3-m*n.mul_ground(15)+q.mul_ground(50)).rem(M)
    need(den.gcd(M).degree()==0)
    I = (num**2*den.invert(M)**3).rem(M)
    out = I
    for bit in bin(31)[3:]:
        out = (out*out).rem(M)
        if bit=="1":
            out = (out*I).rem(M)
    need(M.gcd(out-I).degree()==0)
    print("Projective B5 exclusion verified at 31. Residual degree", M.degree())


if __name__=="__main__":
    exclude_projective_B5(example(identities()))

