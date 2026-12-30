"""Exact checks for Wall-Translation-Gonality.md. Python 3, standard library."""
from itertools import product


def check_quadrics():
    # Expand the chord law first, replacing Y^2 and d^2 by the two
    # cubics. The -2*d*Y term is common. The difference has separate
    # degrees <= (3,3,1,1,1), so this full grid proves the identity.
    count = 0
    for x, a, p, q, t in product(range(4), range(4), range(2), range(2), range(2)):
        u = x*x
        rhs = t*(u-2*a*x+a*a)+a*u+(a*a+p)*x+(p*a+2*q)
        lhs = (t-x-a)*(x-a)**2 + (x**3+p*x+q) + (a**3+p*a+q)
        assert lhs == rhs
        count += 1
    # The mixed term is visible at (x,Y)=(3,5), (a,d)=(1,1)
    # on y^2=x^3-x+1. Their sum has x coordinate zero.
    assert (3-1)**2 * 0 == 9+(1-1)*3-1+2-2*5
    print("Chord polynomial identity:", count, "grid values, signed control passed")


def check_contacts():
    # Local model at a pole of x(v+b_i): t = 1-x(v+b_i).
    # f_i = 1 and other f_j have order -2. The cleared intersection
    # multiplicities must be 4 and 0, not the raw orders 0 and -2.
    def cleared(order, t_pole, v_mult):
        return order+t_pole+2*v_mult
    assert cleared(0, 2, 1) == 4 and cleared(-2, 2, 0) == 0
    assert cleared(-1, 1, 0) == 0 and (-1) % 2 == 1  # odd pole fails the square test
    # t=-x(v+b0) with v=id: Z has graphs b0 and -2v-b0
    # intersecting in E[2]-translates. Both have genus 1.
    assert 2*4 == 4*2+4*(1-1)
    # n=16*m+r, m=64+h, 0<=r<=15. The minimum gap B-4*(n-5)
    # occurs at r=15 and is h^2+65*h+26. Check its coefficients
    # by interpolation, including the failure one block earlier.
    def gap(h):
        m = 64+h
        return m*(m+1)+2-4*(16*m+15-5)
    for h in (-1, 0, 1):
        assert gap(h) == h*h+65*h+26
    assert gap(-1) < 0 < gap(0)
    print("Contact models passed. Worst gap at m=64+h: h^2+65*h+26")


def check_array():
    # Encode a+b*w, w^2+w+1=0, as the pair (a,b). Laurent entries
    # have only the powers z^2, 1, z^-2, in that order.
    def mul(x, y):
        a, b = x
        c, d = y
        return (a*c-b*d, a*d+b*c-b*d)

    def add(x, y):
        return tuple((a+c, b+d) for (a,b),(c,d) in zip(x,y,strict=True))

    def scale(sign, v):
        return tuple((sign*a, sign*b) for a,b in v)

    unity = [(1,0), (0,1), (-1,-1)]
    zero = ((0,0),)*3
    two = ((0,0),(2,0),(0,0))
    # S_j=w^(2j)*z^2+w^(-2j)*z^-2
    s = [(unity[2*j % 3], (0,0), unity[-2*j % 3]) for j in range(3)]
    assert add(s[0], add(s[1], s[2])) == zero
    # Catalogue actual squares up to sign. The field contains i and sqrt(2).
    squares = {two, scale(-1,two)}
    for j, sign in product(range(3), (1,-1)):
        a = unity[j]
        b = tuple(sign*c for c in unity[-j])
        mid = tuple(2*c for c in mul(a,b))
        square = (mul(a,a), mid, mul(b,b))
        squares.update((square, scale(-1,square)))
    rows = [zero, scale(-1,s[0]), s[1], s[2]]
    cols = [two, add(two,s[0]), scale(-1,two), add(scale(-1,two),s[0])]
    assert len(set(rows)) == len(set(cols)) == 4 and zero not in cols
    assert zero not in squares
    assert all(add(r,c) in squares for r,c in product(rows,cols))
    # Leading and trailing coefficient vectors of T1,T2 are independent.
    assert mul(rows[1][0],rows[2][2]) != mul(rows[1][2],rows[2][0])
    assert add(rows[1], two) in squares and add(rows[1], s[0]) not in squares
    print("4 x 4 array: 16 nonzero squares, 8 slots, nonconstant T2/T1")


if __name__ == "__main__":
    check_quadrics()
    check_contacts()
    check_array()
