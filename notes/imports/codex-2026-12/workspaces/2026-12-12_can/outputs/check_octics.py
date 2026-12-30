"""Exact checks for the two real starting configurations in real-octics.md.

Requires SymPy. Run without Python's -O flag. These checks cover the explicit
identities, not the geometric approximation argument.
"""
import sympy as s

x, u, v = s.symbols("x u v")
rt = s.sqrt(2)
zero = s.zeros(9, 1)
one = s.Matrix([1, 0, 0, 0, 1, 0, 0, 0, 0])
P = s.eye(9)[:, 1]
Y = s.eye(9)[:, 5]


def check(b, real_count):
    # Work in the product Q[x]/(x^4+4) x Q[x]/(x^5-x-b).
    m = s.Poly(x**5 - x - b, x)
    assert m.count_roots(-s.oo, s.oo) == real_count
    assert m.discriminant() != 0

    def mult(a):
        q4 = s.zeros(4)
        q5 = s.zeros(5)
        for i in range(3):
            q4[i+1, i] = 1
        for i in range(4):
            q5[i+1, i] = 1
        q4[0, 3] = -4
        q5[0, 4], q5[1, 4] = b, 1
        return s.diag(sum((a[i]*q4**i for i in range(4)), s.zeros(4)),
                      sum((a[i+4]*q5**i for i in range(5)), s.zeros(5)))

    def moment(a, k):
        return s.expand((mult(a)**k).trace())

    p, y = mult(P), mult(Y)
    assert p*y == s.zeros(9)
    assert [moment(P, j) for j in range(1, 6)] == [0, 0, 0, -16, 0]
    assert [moment(Y, j) for j in range(1, 6)] == [0, 0, 0, 4, 5*b]
    p2, y2 = p*P, y*Y
    # Seven gradients plus the two trace conditions on the full vector space.
    grads = [(one, zero), (zero, one), (P, zero), (Y, P), (zero, Y),
             (p2, zero), (zero, p2), (y2, zero), (zero, y2)]
    assert s.Matrix.hstack(*(a.col_join(c) for a,c in grads)).rank() == 9

    # An explicit direction supported on the second block.
    e5 = s.eye(9)[:, 4]
    D = y**4*e5 - (5*b/4)*y**3*e5 + (25*b*b/16)*y2 - s.Rational(4,5)*e5
    assert all((mult(a)*mult(D)).trace() == 0 for a,_ in grads)
    assert s.Matrix.hstack(one, P, Y, p2, y2, y*D).rank() == 6

    R = P+rt*Y
    Z = mult(R)*R
    assert [moment(R,j) for j in range(1,6)] == [0, 0, 0, 0, 20*rt*b]
    assert s.Matrix.hstack(R,P,Z).rank() == 3
    a = R+u*P+v*Z
    assert moment(a, 1) == moment(a, 2) == 0
    conic = s.cancel(moment(a,3)/(3*v))
    quartic = moment(a,4)
    assert s.Poly(conic,u,v).total_degree() == 2
    pair = s.Matrix([conic,quartic])
    assert pair.subs({u:0,v:0}) == s.zeros(2,1)
    jac = pair.jacobian([u,v]).subs({u:0,v:0})
    assert jac.det() == -1280*rt*b

    # Independent generic-pencil example in dimension nine.
    f = s.Poly(x**9+x**5+1, x)
    det = 9*f - s.Poly(x,x)*f.diff()
    assert det.as_expr() == 4*x**5+9
    assert f.discriminant() != 0 and det.discriminant() != 0
    assert f.gcd(det).degree() == 0
    print(f"{real_count} real roots, b={b}, ranks 9 and 6, Jacobian determinant {jac.det()}")


if __name__ == "__main__":
    check(s.Integer(1), 1)
    check(s.Rational(1,4), 3)
