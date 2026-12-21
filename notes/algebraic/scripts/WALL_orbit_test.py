"""Coefficient test in Wall-Reciprocal-Lift §6, over the rationals.

D has roots X_i = s_i**2. G has roots -t_j. These are NOT the original
input polynomial and a polynomial with roots +t_j. See the hypotheses
in the note, particularly for interpreting an irreducible result.
"""
from itertools import combinations
from math import comb, prod

from sympy import Matrix, Poly, QQ, eye, kronecker_product, resultant, symbols, zeros

Z, U = symbols("Z U")


def companion(P):
    """Matrix of multiplication by the input variable in ascending powers."""
    p = P.monic()
    n = p.degree()
    return Matrix(n, n, lambda i, j: -p.nth(i) if j == n-1 else int(i == j+1))


def criterion_polynomial(D, G):
    """Output monic P(Z) with the marked values as roots."""
    X, T = companion(D), -companion(G)
    n, k = X.rows, T.rows
    if n % 2:
        M = kronecker_product(X,T) + kronecker_product(eye(n),T*T)
    else:
        pairs = list(combinations(range(n),2))
        # Exterior square of X + t I over the helper algebra, BEFORE
        # restricting scalars. No pairs from different helper slots.
        def minor(i, j, u, v):
            return X[i,u]*X[j,v] - X[i,v]*X[j,u]

        def linear(i, j, u, v):
            return (X[i,u]*int(j == v) + int(i == u)*X[j,v]
                    - X[i,v]*int(j == u) - int(i == v)*X[j,u])

        def coeff(fun):
            return Matrix([[fun(i,j,u,v) for u,v in pairs] for i,j in pairs])

        M = (kronecker_product(coeff(minor),eye(k))
             + kronecker_product(coeff(linear),T)
             + kronecker_product(eye(comb(n,2)),T*T))
    return Poly.from_list(M.charpoly().all_coeffs(),Z,domain=QQ)


def recover(P):
    """Return W such that W(Z)^2 = Z mod P, or None on nonsquare."""
    if P.degree() <= 0 or not P.nth(0) or not P.is_irreducible:
        raise ValueError("need irreducible P of positive degree with nonzero constant")
    split = Poly(P.as_expr().subs(Z,U**2),U,domain=QQ).factor_list()[1]
    if len(split) == 1:
        return None
    assert len(split) == 2 and all(f.degree() == P.degree() and e == 1 for f,e in split)
    f = split[0][0]
    A, B = (Poly(sum(f.nth(j)*Z**(j//2) for j in range(i,P.degree()+1,2)),Z,domain=QQ)
            for i in (0,1))
    W = (-A*B.invert(P)).rem(P)
    assert (W**2 - Poly(Z,Z,domain=QQ)).rem(P).is_zero
    return W


def witness_test(D, G):
    """Factorization test and witness polynomial for the symmetric target case."""
    P = criterion_polynomial(D, G)
    return P, recover(P)


def square_witness(D, G, W):
    """Return v(X,t), b(t) with v^2=b(t)*(X+t) modulo D(X), G(-t).

    The returned expressions use Z for X=s^2 and U for t. Requires a
    successful witness_test. Only rational coefficient operations are used.
    """
    # Use the basis 1,t,... here because the output reads the entries as
    # coefficients of t^j. Negating the original matrix keeps the (-t)^j basis.
    A, B = companion(D), companion(Poly(G.as_expr().subs(Z,-Z),Z,domain=QQ))
    n, k = A.rows, B.rows
    X = kronecker_product(A,eye(k))
    t = kronecker_product(eye(n),B)
    Q = X+t
    I = eye(n*k)
    if n % 2:
        C = zeros(n*k)
        M = Q*t
        for a in W.all_coeffs():
            C = M*C + a*I
    else:
        tr = zeros(n)
        for i in range(n):
            tr[0,i] = (A**i).trace()
        off = kronecker_product(tr,eye(k))-I
        S = zeros(n*k)
        for a in W.all_coeffs():
            S = Q*S*Q + a*off
        trace_Q = A.trace()*I + n*t
        C = Q+S
        if C*C != trace_Q*C:
            C = Q-S
        assert C*C == trace_Q*C and C.rank() == k
    col = next(C[:,j] for j in range(0,n*k,k) if not C[:,j].is_zero_matrix)
    V = zeros(n*k)
    for i in range(n):
        v = zeros(k)
        for j in reversed(range(k)):
            v = B*v + col[i*k+j]*eye(k)
        V += kronecker_product(A**i,v)
    scalar = Q.inv()*V**2
    b = scalar[:k,:k]
    assert scalar == kronecker_product(eye(n),b) and b.det() != 0
    assert V**2 == scalar*Q
    return (sum(col[i]*Z**(i//k)*U**(i%k) for i in range(n*k)),
            sum(b[i,0]*U**i for i in range(k)))


def check():
    # Compare the operator formula with the products in split coordinates.
    for xs in ([3, 11, 23], [3, 11, 23, 41]):
        ts = [2, 4, 7]
        D = Poly(prod(Z-x for x in xs),Z,domain=QQ)
        G = Poly(9*prod(Z+t for t in ts),Z,domain=QQ)
        values = ([t*(x+t) for t in ts for x in xs] if len(xs) % 2 else
                  [(x+t)*(y+t) for t in ts for x,y in combinations(xs,2)])
        assert criterion_polynomial(D,G) == Poly(prod(Z-v for v in values),Z,domain=QQ)

    # Both directions on primitive marked-value fields. These controls
    # test the operator and square extraction, not the existence of an orbit.
    for n in (3,4):
        f = prod(U-5*2**i for i in range(n))-5
        q = U**2/2 if n % 2 else 3*U**2
        D = Poly(resultant(f,Z+2-q,U),Z,domain=QQ).monic()
        assert D.count_roots(0,100000) == n
        P, W = witness_test(D,Poly(Z+2,Z,domain=QQ))
        assert W is not None
        for root in (W,-W):
            v, b = square_witness(D, Poly(Z+2,Z,domain=QQ), root)
            assert b > 0 and Poly(v**2-b*(Z+2),Z,domain=QQ).rem(D).is_zero
        Pbad, bad = witness_test(D,Poly(Z+3,Z,domain=QQ))
        assert bad is None
        print(f"n={n}: split degrees {P.degree()}+{P.degree()}, "
              f"negative control irreducible of degree {2*Pbad.degree()}.")
    # Two conjugate shifts in a single quotient. Solve
    # (t+1)(t+4) = (110*t+201)^2 / 10000 for t.
    D = Poly((Z-1)*(Z-4),Z,domain=QQ)
    G = Poly((201-110*Z)**2-10000*D.as_expr(),Z,domain=QQ)
    assert G.is_irreducible and G.count_roots(-100,0) == 2
    P, W = witness_test(D,G)
    for root in (W,-W):
        v, b = square_witness(D,G,root)
        for x in (1,4):
            delta = (v**2-b*(Z+U)).subs(Z,x)
            assert Poly(delta,U,domain=QQ).rem(Poly(G.as_expr().subs(Z,-U),U,domain=QQ)).is_zero
    # Recover a rank-one matrix up to the single global choice of sign.
    y = Matrix([2,3,-5,7])
    for sign in (1,-1):
        A = 3*y*y.T
        M = sign*A + (1-sign)*Matrix.diag(*A.diagonal())
        def rank_one(C):
            return C*C == C.trace()*C and C.trace() != 0 and C.rank() == 1
        assert rank_one(M) == (sign == 1)
        assert rank_one(2*Matrix.diag(*M.diagonal())-M) == (sign == -1)
        assert all(A[i,0]**2 == A[0,0]*A[i,i] for i in range(4))
    print("Split products and both matrix orientations passed.")


if __name__ == "__main__":
    check()
