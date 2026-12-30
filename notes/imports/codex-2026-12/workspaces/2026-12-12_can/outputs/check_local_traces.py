"""Symbolic expansion for the three scalings in local-traces.md. Run without -O."""
import sympy as S
from itertools import product
from functools import lru_cache
x, y, Q, R, D, J, m8, m9 = S.symbols('x y Q R D J m8 m9')
@lru_cache(None)
def moment(j, terms):
    # e = z^3. Replace e's before evaluating all other moments.
    j += 3*terms.count("e")
    s = "".join(t for t in terms if t!="e")
    if s=="":
        return S.Integer(0) if 1<=j<=7 else {8:m8,9:m9}.get(j,S.Symbol("p"+str(j)))
    data={(0,"vv"):Q,(0,"vw"):R,(0,"ww"):D,(1,"vv"):J,
          (4,"v"):0,(4,"w"):1,(4,"d"):0,(5,"v"):S.Symbol("s")}
    return data.get((j,s), S.Symbol("p"+str(j)+s))

def trace(j, A, k):
    return S.expand(sum(S.prod(A[b] for b in items)*moment(j,tuple(sorted(items)))
                    for items in product(A,repeat=k)))

for c,a,b,deg in [(1,1,0,6),(2,3,2,18),(3,2,1,11)]:
    q = Q*x**(2*a)+2*R*x**(a+b)*y+D*x**(2*b)*y**2
    A = {'d':1,'v':x**a,'w':x**b*y,'e':-q/2}
    t=-trace(1,A,2)/2
    C=trace(0,A,3)+3*t*trace(2,A,2)+3*t**2*trace(4,A,1)
    if c>=2:C=C.subs(m8,0)
    if c==3:C=C.subs(m9,0)
    P=S.Poly(S.expand(C),x)
    assert P.degree()==deg
    goal=[-Q**3*m9/8+3*Q**2*m8*(Q*y-J)/8,
          -Q**3*m9/8+3*Q**2*y**3/4,
          3*Q**2*(y**3-2*S.Symbol("s")*y)/4][c-1]
    assert S.expand(P.LC()-goal)==0
    print("case",c,"degree",P.degree(),"coefficient",S.factor(P.LC()))
