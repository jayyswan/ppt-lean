"""Exact split examples, target q3 and the degree-20 auxiliary polynomial.
Python 3 with SymPy. Use --emit to print coefficients in descending order.
"""
import sys
from sympy import symbols, Poly, Rational, subresultants, eye, Matrix, zeros, binomial

x,y,t=symbols('x y t')
two=[[1,-4,3],[4,-3,4],[-2,0,-1],[-1,-3,0],[3,2,-4],[-4,0,1],[3,-4,-4],[2,-1,-4],[-6,13,5]]
eight=[[-2,3,1],[-4,-2,0],[-3,-4,4],[3,1,3],[1,2,4],[1,-4,1],[-2,2,4],[-2,3,-2],[8,-1,-15]]
f=Poly(t**9-4*t**8-148*t**7+461*t**6+6268*t**5-13296*t**4-81715*t**3+88440*t**2+151202*t+1,t)
witness=[[3000010496,2000024239,-4000014124],[1587046540,3664909138,-2135480817],
         [-2901416180,-1993452113,2411614061],[-276345114,-521078682,367622009],
         [227937869,158226229,-198721473],[10569630,17060512,-14404434],
         [-5212719,-3899835,4860074],[-98396,-140831,131343],[34150,27234,-33358]]


def need(ok):
    if not ok:
        raise ArithmeticError("auxiliary certificate failed")


def split(w):
    need(all(sum(col)==0 for col in zip(*w)))
    z=[a+x*b+y*c for a,b,c in w]
    return [sum(q**i for q in z).expand() for i in range(2,6)]


def nonsplit(w):
    # Multiplication by t and by the three chosen elements in Q[t]/f.
    M=eye(9)[:,1:].row_join(Matrix([-f.nth(i) for i in range(9)]))
    need(M.charpoly().all_coeffs()==f.all_coeffs())
    U=[sum((w[i][j]*M**i for i in range(9)),zeros(9)) for j in range(3)]
    bases=[9*a-a.trace()*eye(9) for a in U]
    need(Matrix.hstack(*[a[:,0] for a in bases]).rank()==3)
    powers=[[eye(9)] for _ in range(3)]
    for i in range(3):
        for j in range(5):
            powers[i].append(powers[i][-1]*bases[i])
    def mom(n):
        return sum(binomial(n,i)*binomial(n-i,j)*x**i*y**j*
                   (powers[1][i]*powers[2][j]*powers[0][n-i-j]).trace()
                   for i in range(n+1) for j in range(n+1-i))
    return list(map(mom,[2,3,4,5]))


def shapes(R,tests):
    for p,want in tests:
        g=R.set_modulus(p)
        need(g.degree()==R.degree() and g.is_sqf)
        need(sorted(u.degree() for u,m in g.factor_list()[1])==want)


def check(m,nreal,tests):
    a,b,c,d=m
    Q=Poly(6*c-a*a,x,y).primitive()[1].as_expr()
    G=Poly(18*d-5*a*b,x,y).primitive()[1].as_expr()
    need(Poly(Q,y).degree()==4 and Poly(G,y).degree()==5)
    seq=subresultants(G,Q,y)
    need(Poly(seq[-2],y).degree()==1)
    R=Poly(seq[-1],x).primitive()[1]
    if R.LC()<0:R=-R
    need(R.degree()==20 and R.is_sqf)
    A,B=Poly(seq[-2],y).all_coeffs()
    need(Poly(A,x).gcd(R).degree()==0)
    shapes(R,tests)
    intervals=R.intervals()
    need(len(intervals)==nreal)
    print("Degree 20, real roots",len(intervals),"verified",tests)
    return R


if __name__=="__main__":
    check(split(two),2,[(13,[1,19]),(59,[20]),(139,[1,2,3,3,11])])
    check(split(eight),8,[])
    shapes(f,[(11,[2,7]),(29,[1,8]),(41,[9])])
    need(f.count_roots()==9)
    R=check(nonsplit(witness),2,[(7,[1,19]),(17,[2,7,11]),(19,[20])])
    need([interval for interval,m in R.intervals()]==[(Rational(1,2),1),(3,4)])
    print("q3 intervals",R.intervals())
    if "--emit" in sys.argv:
        print(*R.all_coeffs(),sep="\n")

