"""Check MUTUAL-GRAPHS.md. SymPy and python-flint, no numerical solver."""

from math import factorial, comb
import sympy as sp
from flint import nmod_mat, nmod_poly
from legendre_shears import critical, c


def norm(g):
    return sum(abs(v) for v in g.all_coeffs())


def seed(n):
    h = critical(n)
    f = sp.Poly(h.as_expr().subs(c, 16*c)/16**11, c, domain=sp.QQ)
    X = sp.Poly(c, c, domain=sp.QQ)
    assert norm(f-X**11) < sp.Rational(1,2)
    u = X**6
    for i in range(5,1,-1):
        err = (u*u.diff()-6*f).nth(5+i)
        u -= err/(6+i)*X**i
    v = u*u.diff()-6*f
    assert v.degree() <= 6 and norm(u) < sp.Rational(5,4) and norm(v) < sp.Rational(1,4)
    columns = [(-(u*X**i).diff()) for i in range(2,6)] + [X**i for i in range(7)]
    jac = sp.Matrix(11, 11, lambda i,j: columns[j].nth(i))
    assert abs(jac.det()) == 8*9*10*11
    bound = jac.inv().norm(1)
    print("[exact] n",n,"|U|, |V|, |J^-1|_1",*[float(v) for v in (norm(u),norm(v),bound)])
    print("seed",u.as_expr())
    assert bound == 1
    terms = [v-u*u.diff()]
    for j in range(1,7):
        h = v.diff((c,j))*u**j/factorial(j)
        if j < 6:
            h -= u.diff((c,j+1))*u**(j+1)/factorial(j+1)
        terms.append(sp.Poly(h,c,domain=sp.QQ))
    assert terms[0] == -6*f
    smallest = min(abs(terms[max(0,(i-7)//5)].nth(i)) for i in range(37))
    assert smallest > sp.Rational(1,2**180)
    # Uniform l1 norm / derivative bounds on the scaled coefficient ball.
    maj = sum(comb(6,j)*2**j for j in range(7))
    assert 2*maj < 2**11 and 2*maj*7 < 2**14
    s = sp.Rational(1,2**320)
    rho = sp.Rational(1,2**240)
    assert 2**11*s < rho/2 and 12*rho+2**14*s < sp.Rational(1,2)
    assert 2**14*rho+2**11*s < smallest
    print("[exact] |s| <= 2^-320, radius 2^-240, coefficient lower bound",float(smallest))
    print("[exact] composition support 0 through 36 on the branch")
    return f,u,v


def formal(f, u, v, p, count):
    """Power series of (1) over F_p, with coefficients in F_p[X]/f."""
    def reduce_poly(g):
        return nmod_poly([int(d.p)*pow(int(d.q),-1,p) % p
                          for d in reversed(g.all_coeffs())],p)
    f = reduce_poly(f)
    X = nmod_poly([0,1],p)
    zero = X*0
    one = zero+1
    assert f.degree() == 11 and f.gcd(f.derivative()).degree() == 0
    U = [reduce_poly(u)]
    V = [reduce_poly(v)]
    # F=X+sU, powers[j]=F^j, diffs[j]=(F^j-X^j)/(sU).
    powers = [[X**j] for j in range(7)]
    diffs = [[j*X**(j-1) if j else zero] for j in range(7)]
    quot = [sum((U[0][j]*diffs[j][0] for j in range(2,7)),zero)]
    assert (V[0]-U[0]*quot[0]) % f == 0
    for k in range(1,count):
        powers[0].append(zero)
        diffs[0].append(zero)
        for j in range(1,7):
            powers[j].append((X*powers[j-1][k]+sum(
                (U[r]*powers[j-1][k-1-r] for r in range(k)),zero)) % f)
            diffs[j].append((powers[j-1][k]+X*diffs[j-1][k]) % f)
        def evaluate(series, basis, lo):
            return sum((int(series[r][j])*basis[j][k-r]
                        for r in range(k) for j in range(lo,7)),zero)
        quot.append(evaluate(U,diffs,2))
        rhs = (evaluate(V,powers,0)-sum((U[r]*quot[k-r] for r in range(k)),zero)) % f
        du = zero
        for i in range(5,1,-1):
            e = int((rhs-(U[0]*du).derivative())[5+i])
            du += (e*pow(6+i,-1,p) % p)*X**i
        dv = (U[0]*du).derivative()-rhs
        assert dv.degree() <= 6
        U.append(du)
        V.append(dv)
        quot[k] += du.derivative()
    # Independent substitution by Horner after truncation.
    A = [zero]*count
    for j in range(6,-1,-1):
        A = [(X*A[k]+sum((U[r]*A[k-1-r] for r in range(k)),zero)
              -int(U[k][j])+int(V[k-1][j] if k else 0)) % f for k in range(count)]
    assert all(not a+b for a,b in zip(A,U))
    return nmod_poly([int(a[2]) for a in U],p)


def test(f,u,v,p):
    assert sp.isprime(p)
    N = 350
    a = formal(f,u,v,p,N)
    cols = []
    t = nmod_poly([1],p)
    for i in range(11):
        for j in range(31):
            cols.append([0]*j+[int(t[k]) for k in range(N-j)])
        t = (t*a).truncate(N)
    r = nmod_mat(cols,p).rank()
    assert r == 341
    print("[exact mod p] p",p,"series rank",r,"of",len(cols))


if __name__ == "__main__":
    for n in (23,24):
        data = seed(n)
        for p in (1000003,1000033):
            test(*data,p)
