"""Exact proof-step checks for Wall-Sine-Ramification §§4–6. Standard library."""
from fractions import Fraction as Q


def reduce_power_table(p, triple, n):
    # Characteristic polynomial T^3(T^2-1) or T(T^2-1)^2.
    tail = [0, 0, 0, 1, 0] if triple else [0, -1, 0, 2, 0]
    rem = [1, 0, 0, 0, 0]
    rows = []
    for _ in range(n+1):
        rows.append(rem)
        rem = [(u+rem[4]*v) % p for u, v in zip([0]+rem[:4], tail)]
    return rows


def moments(p):
    # Multiplication by T in the finite quotient is periodic from exponent p.
    # The claimed remainders there depend only on parity and residue mod p.
    for triple in [True, False]:
        rows = reduce_power_table(p, triple, 3*p)
        assert rows[3*p] == rows[p]
        for j in range(p, 3*p):
            i = 1 if j % 2 else 2
            weight = 0 if triple else (j*pow(i, -1, p)) % p
            expected = [((1-weight)*a+weight*b) % p
                        for a, b in zip(rows[i*p], rows[i])]
            assert expected == rows[j]
    print("Confluent moments exact on both periods mod", p)


def surviving_block():
    p, e, a = 29, 67, 2**15
    assert all(all(v % i for i in range(2, v) if i*i <= v) for v in [p, e])
    power = p**3
    assert e > 2*p and power-1 == e*364 and power < a*e
    # After z=1+tau Y and division by tau^power. Coefficients of z^(2P)-1
    # at j<P must be divisible by p, hence vanish after division as ae>P.
    c, nonzero = 1, []
    for j in range(1, 2*power+1):
        c = c*(2*power-j+1)//j
        if j <= power and c % p:
            nonzero.append((j, c % p))
    assert nonzero == [(power, 2)]
    # -tau^(P-1) z^(P-1)(z^2-1) contributes -2Y.
    assert (2*power-2) % p
    delta = Q(1, a*e)
    sigma = min(p**j*delta+3-j for j in range(4))
    assert sigma == power*delta
    print("Shallow survivor, degree", e, "distances", delta, sigma)


def quadratic_annulus():
    # w^2=1+t, t=X^2. Two expansions of one branch.
    # Inside v(t)>0, leading nonconstant term t/2.
    # Outside v(t)<0, leading term X. Verify coefficients and unit changes.
    s = [Q(1)]
    for i in range(1, 24):
        s.append(s[-1]*(Q(1, 2)-i+1)/i)
    for i in range(len(s)):
        assert sum(s[j]*s[i-j] for j in range(i+1)) == int(i <= 1)
        assert s[i].denominator & (s[i].denominator-1) == 0
    # Check v(w'-w)=W(T)+(delta-T) by exact rational examples.
    # w near 1, t=w^2-1. In the outer region use t=w^2-1 with w large.
    p = 29

    def val(x):
        assert x != 0
        def order(n):
            k = 0
            while n % p == 0:
                k += 1
                n //= p
            return k
        return order(x.numerator)-order(x.denominator)

    for r, W in [(Q(1+p**2), lambda T: T), (Q(1, p**2), lambda T: T/2)]:
        for ratio in [2, 1+p**2]:
            z = 1+(r-1)*ratio if r > 1 else r*ratio
            t, t2 = r*r-1, z*z-1
            T, delta = val(t), val(t2-t)
            assert delta >= T and val(z-r) == W(T)+delta-T
    print("Quadratic branches verified at equal and deeper input distances")


def count():
    M = 20
    def bound(v):
        return 4+4*2*M*(2*M+2*M*(14+8*(3+v)))
    assert bound(0) < 10**6 and bound(1)-bound(0) < 10**6
    print("Block bound:", bound(0), "+", bound(1)-bound(0), "* v_p(a)")


if __name__ == "__main__":
    moments(29)
    moments(401)
    surviving_block()
    quadratic_annulus()
    count()
