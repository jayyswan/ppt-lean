"""Exact split-coordinate calculations in both six-trace notes. Requires SymPy."""
from itertools import combinations
import sympy as s


def pencil(a, size, factor, coefficients):
    z, lam = s.symbols("z lam")
    free = s.symbols(f"u1:{size+1}")
    y = [0, 0, *free] + [0]*(len(a)-size-2)

    def H(j):
        return sum(s.binomial(j, 2*k) * ai**(j-2*k) * wi**k
                   for ai, wi in zip(a, y) for k in range(j//2+1))

    rhs1, rhs2 = -H(2), -H(3)/3
    y[0] = (rhs2 - a[1]*rhs1)/(a[0]-a[1])
    y[1] = rhs1 - y[0]
    assert all(s.expand(H(j)) == 0 for j in (1, 2, 3))

    def matrix(form):
        hom = s.Poly(form, *free).homogenize(z).as_expr()
        vec = s.Matrix([z, *free])
        mat = s.hessian(hom, vec)/2
        assert s.expand((vec.T*mat*vec)[0]-hom) == 0
        return mat

    Q, B = matrix(H(4)), matrix(H(5)/5)
    det = s.Poly((B-lam*Q).det(method="domain-ge"), lam)
    assert det.all_coeffs() == [factor*i for i in coefficients]
    mod7 = s.Poly.from_list(coefficients, gens=lam, modulus=7)
    assert mod7.degree() == size+1 and mod7.gcd(mod7.diff()).degree() == 0
    if size == 7:
        assert int(mod7.discriminant()) % 7 == 4
    print("Regular pencil:", det.as_expr().factor())


def transverse_columns():
    # Cyclotomic arithmetic using q = exp(pi*i/9). Columns h_0,...,h_4.
    q = s.Symbol("q")
    phi = s.cyclotomic_poly(18, q)

    def col(i, j):
        return s.Matrix([sum(q**((i*(k-l)+j*l) % 18) for l in range(k+1))
                         for k in range(5)])

    def remainder(cols):
        return s.rem(s.Matrix.hstack(*cols).det(method="berkowitz"), phi, q)

    primary = col(0, 9)
    upper = [col(i, -i) for i in range(1, 9)]
    assert remainder(upper[:5]) != 0
    chosen = next(idx for idx in combinations(range(8), 4)
                  if remainder([primary]+[upper[i] for i in idx]) != 0)
    print("For signature (5,2), use real pair indices:", [1+i for i in chosen])
    assert remainder([col(i, i+1) for i in (1, 3, 5)] +
                     [col(-i, -i-1) for i in (1, 3)]) != 0
    print("Rank-five minors verified for the three degree-nine assignment rules.")


if __name__ == "__main__":
    pencil(list(range(-4, 5)), 4, -36, [3485,15900,457,-60984,-49218,1260])
    pencil([-9,-6,-3,0,1,2,3,5,7], 7, s.Rational(-64,9),
           [1831631,-2124726,-94399733,180379728,846683793,-1801577646,
            -550294479,1414756692,51744420])
    transverse_columns()
