from sympy import *
z,h= symbols('z h')
t=Symbol('t')
f=Poly(t**9+90*t**8+1996*t**7-839*t**6-29942*t**5+3899*t**4+113892*t**3-18095*t**2-53271*t+4077,t)
def moments(f):
 g=f.as_expr().subs(t,z)
 new=[9]
 for j in range(1,7):
    new.append(expand(sum((-1)**(k-1)*diff(g,z,k)/factorial(k)*g**(k-1)*(k if k==j else new[j-k]) for k in range(1,j+1))))
 return [Poly(sum(binomial(j,k)*(-new[1])**(j-k)*9**k*new[k] for k in range(j+1)),z) for j in range(7)]
if __name__=='__main__':
 p=moments(f)
 C=p[3].as_expr()+3*p[2].as_expr()*h-720*h**3
 F=p[5].as_expr()+5*p[4].as_expr()*h+10*p[3].as_expr()*h**2+10*p[2].as_expr()*h**3-59040*h**5
 s=subresultants(F,C,h);print([degree(x,h) for x in s],flush=True)
 R=Poly(s[-1],z).primitive()[1]
 print(R.degree(),R.sqf_list()[0],[(a.degree(),m) for a,m in R.sqf_list()[1]],flush=True)
 G=Poly(f.as_expr().subs(t,z),z)
 while R.rem(G).is_zero:R=R.exquo(G)
 A,B=Poly(s[-2],h).all_coeffs()
 print(R.degree(),R.gcd(Poly(A,z)).degree(),flush=True)
 print('first primes:')
 for q in primerange(11,450):
    if R.LC()%q==0 or G.discriminant()%q==0:continue
    M=R.set_modulus(q)
    if not M.is_sqf:continue
    aa,bb=Poly(A,z,modulus=q),Poly(B,z,modulus=q)
    if M.gcd(aa).degree():continue
    y=-((bb*aa.invert(M)).rem(M));print(aa.domain,bb.domain,M.domain,y.domain)
    def w(j):
        a=Poly(0,z,modulus=q)
        for k in range(j+1):
            d=p[k].set_modulus(q).mul_ground(int(binomial(j,k)))
            a=(a*y+d).rem(M)
        return (a+(y.mul_ground(-9))**j).rem(M)
    m,n,r=[w(j).set_modulus(q) for j in (2,4,6)]
    den=(m*m-n.mul_ground(10)).rem(M)
    num=(m**3-m*n.mul_ground(15)+r.mul_ground(50)).rem(M)
    if den.gcd(M).degree():continue
    val=(num*den.invert(M)).rem(M)
    val=(val**2*den.invert(M)).rem(M)
    a=val
    for b in bin(q)[3:]:
        a=(a*a).rem(M)
        if b=='1':a=(a*val).rem(M)
    d=M.gcd(a-val).degree()
    print(q,d,flush=True)
    if not d:break
