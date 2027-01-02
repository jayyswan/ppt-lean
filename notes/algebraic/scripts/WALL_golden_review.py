"""Exact arithmetic checks for Audit-Golden-Slice.md, with no dependencies."""
from fractions import Fraction as Q
from math import comb
from itertools import combinations


def add(*polys):
    return [sum(p[i] for p in polys if i < len(p))
            for i in range(max(map(len, polys)))]


def scale(c, f):
    return [c*a for a in f]


def mul(*polys):
    ans = [1]
    for f in polys:
        new = [0]*(len(ans)+len(f)-1)
        for i, a in enumerate(ans):
            for j, b in enumerate(f):
                new[i+j] += a*b
        ans = new
    return ans


def divmod_poly(f, g):
    a = list(f)
    q = [0]*(len(f)+1-len(g))
    for k in reversed(range(len(q))):
        q[k] = Q(a[k+len(g)-1], g[-1])
        for j, b in enumerate(g):
            a[k+j] -= q[k]*b
    return q, a[:len(g)-1]


def simple_minor(n):
    # P has the unique double root (n-1)/n. Only its n-2 simple
    # roots may be used in the second-order obstruction.
    c = n-1
    u0 = Q(c,n)
    P = [u0**c/n]+[0]*(n-2)+[-1,1]
    J, rem = divmod_poly(P, mul([-u0,1],[-u0,1]))
    assert not any(rem)
    v = [-c,n]
    columns = [[1], mul(v,v), mul([0]*(n-3)+[1], v, v, v)]
    A, B, C = [divmod_poly(p+[0]*n,J)[1] for p in columns]
    for i,j,k in combinations(range(n-2),3):
        det = (A[i]*(B[j]*C[k]-B[k]*C[j])
               -B[i]*(A[j]*C[k]-A[k]*C[j])
               +C[i]*(A[j]*B[k]-A[k]*B[j]))
        if det:
            print(f"n={n} rows={i,j,k} nonzero determinant {det}")
            return
    raise AssertionError(("rank less than 3", n))


def jets(n):
    c = n-1
    R = [1]
    for _ in range(3):
        derivative = [i*a for i,a in enumerate(R)][1:] or [0]
        R = mul([1,-1],add(R,scale(-1,mul([0,1],[1,c],derivative))))
    assert R[5] == -3*c*c and R[4] == 5*c*c-2*c
    # Solve X^n - t X^(n-1) = 1 at X(0)=1 through order three.
    z = [Q(1),Q(1,n),Q(n-1,2*n*n),Q((n-1)*(n-2),3*n**3)]
    p = [1]
    for _ in range(n-1):
        p = mul(p,z)[:4]
    assert mul(p,add(z,[0,-1]))[:4] == [1,0,0,0]


def chebyshev(n):
    a,b = [2],[0,1]
    for _ in range(1,n):
        a,b = b,add([0]+b,scale(-1,a))
    return b


def traces(n,T,b):
    F = add(chebyshev(n),scale(-T,chebyshev(n-1)),[b])
    assert F[-1] == 1
    # Ordinary power sums via Newton, independently composed with C_k.
    S = [n]
    for k in range(1,n+1):
        S.append(-k*F[n-k]-sum(F[n-j]*S[k-j] for j in range(1,k)))
        assert sum(a*v for a,v in zip(chebyshev(k),S)) == T**k-(n*b if k==n else 0)
    # Verify lifted support by direct substitution.
    lifted = [0]*(2*n+1)
    for j,coef in enumerate(F):
        for h in range(j+1):
            lifted[n-j+2*h] += coef*comb(j,h)
    assert {i:a for i,a in enumerate(lifted) if a} == {0:1,1:-T,n:b,2*n-1:-T,2*n:1}


def exceptional_quartic():
    # Check the residual quotient at X=T, then both choices v^2=+/-1.
    for T in range(-4,5):
        F = add(chebyshev(5),scale(-T,chebyshev(4)),[T**3-3*T])
        assert F == mul([-T,1],[5-T*T,-T,-5,0,1])
    for v2 in (1,-1):
        w = Q(1,4*v2)
        assert 4*v2*w == 1
        assert 6*v2*w*w - 5*v2 - w == -Q(39,8)*v2


if __name__ == "__main__":
    for n in (5,6,7):
        simple_minor(n)
    for n in range(5,41):
        jets(n)
        traces(n,Q(3,7),Q(-5,8))
    exceptional_quartic()
    print("Traces, lifted coefficients, third jets and exceptional quartic passed.")
