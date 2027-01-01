"""Outward dyadic enclosures for Wall-Hidden-Crossings §3.3. No dependencies."""
from fractions import Fraction as Q
from math import isqrt

BITS = 4096
B = 1 << BITS


class I:
    """Closed [lo/B, hi/B], endpoints rounded outwards with integer arithmetic."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        assert lo <= hi
        self.lo, self.hi = lo, hi

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __add__(self, v):
        v = box(v)
        return I(self.lo+v.lo, self.hi+v.hi)

    __radd__ = __add__

    def __sub__(self, v):
        return self + (-v)

    def __rsub__(self, v):
        return v + (-self)

    def __mul__(self, v):
        v = box(v)
        ends = [a*b for a in (self.lo, self.hi) for b in (v.lo, v.hi)]
        return I(min(ends) >> BITS, -((-max(ends)) >> BITS))

    __rmul__ = __mul__

    def inv(self):
        assert self.lo*self.hi > 0, "division interval includes zero"
        return I(B*B//self.hi, -((-B*B)//self.lo))

    def __truediv__(self, v):
        return self * box(v).inv()

    def __rtruediv__(self, v):
        return v * self.inv()

    def sqrt(self):
        return I(isqrt(self.lo*B), isqrt(self.hi*B)+1)

    def sign(self):
        assert self.lo > 0 or self.hi < 0, "unresolved sign"
        return "+" if self.lo > 0 else "-"

    def error_bits(self):
        assert self.lo <= 0 <= self.hi, "predicted equality missed"
        return BITS - max(-self.lo, self.hi).bit_length()


def box(q):
    if isinstance(q, I):
        return q
    return I(int(q.numerator)*B//q.denominator, -((-int(q.numerator)*B)//q.denominator))


def root(center):
    # Certify a tiny dyadic box by opposite signs. The five windows exhaust degree.
    def numerator(x):
        return x*(x*x-16*B*B)*(x*x-64*B*B)-2*B**5

    lo, hi = (center-1)*B, (center+1)*B
    uphill = numerator(lo) < 0
    assert (numerator(hi) > 0) == uphill
    while hi-lo > 1:
        m = (lo+hi)//2
        if (numerator(m) < 0) == uphill:
            lo = m
        else:
            hi = m
    assert numerator(lo)*numerator(hi) < 0
    return I(lo, hi)


M, N = 2048, 55


def binomial_terms(small):
    # v=sum c_m a^m u^m in the basis 1,a,...,a^4 for a=1/X or X.
    lower = [Q(1, 2), 0, -40, 0, 512] if small else [2, -1024, 0, 80, 0]
    assert sum(map(abs, lower)) <= M
    p = [1, 0, 0, 0, 0]
    c, out = Q(1), []
    for m in range(N+1):
        out.append((c*p[3], c*p[4]))
        p = [x+p[4]*y for x, y in zip([0]+p[:4], lower)]
        c *= Q(1-2*m, 2*m+2)
    assert out[3] == (Q(1, 16), 0) and out[4] == (0, Q(-5, 128))
    return out


def branch(j, terms):
    w = 8**j*Q(2, 5)**100
    R = 2*w
    assert 26*(M**5*R**2+w*M**4*R)/(1-M*R) < w/4
    assert 8**5 < 2**100 and w.denominator % 2 and w.numerator % 2**100 == 0
    # u=w-E. Remove the two leading terms exactly before interval iteration.
    coeff = [box(Q(-128, 5)*v4-16*w*v3) for v3, v4 in terms[5:]]
    # For m>N bound both tails after dividing by u^3, uniformly for 0<u<=R.
    tail = (26+16*w)*M**(N+1)*R**(N-2)/(1-M*R)
    e = box(tail).hi
    u = I(box(w/2).lo, box(R).hi)
    for _ in range(65):
        poly = coeff[-1]
        for c in reversed(coeff[:-1]):
            poly = poly*u+c
        new = box(w)-u*u*poly+I(-e, e)
        u = I(max(u.lo, new.lo), min(u.hi, new.hi))
        if u.hi-u.lo <= 16:
            break
    assert u.hi-u.lo < 2**16 and u.lo > 0
    return u


def solve(A, rhs):
    # First ten columns, fixed row and column order. Unresolved pivots fail.
    n = len(A)
    for i in range(n):
        inv = A[i][i].inv()
        for j in range(i+1, n):
            r = A[j][i]*inv
            for k in range(i+1, n):
                A[j][k] = A[j][k]-A[i][k]*r
            rhs[j] = rhs[j]-r*rhs[i]
    w = [None]*n
    for i in reversed(range(n)):
        w[i] = (rhs[i]-sum(A[i][j]*w[j] for j in range(i+1, n)))/A[i][i]
    return w


def block(small, slots):
    terms = binomial_terms(small)
    u = [branch(j, terms) for j in range(11)]
    assert all(x.hi < y.lo for x, y in zip(u, u[1:]))
    shifts = u if small else [1/x for x in u]
    A, rhs = [], []
    # In both systems the first admissible free weight will be tested at 1.
    for x in slots:
        if small:
            row = [1/(1+b/x).sqrt() for b in shifts]
        else:
            row = [1/(x+b).sqrt() for b in shifts]
        g, h = (1-x*x)/(1+x*x), 2*x/(1+x*x)
        vals = (g, 0) if small else (0, h)
        for r, p in zip([row, [-b*z for b, z in zip(shifts, row)]], vals):
            A.append(r[:-1])
            rhs.append(p-r[-1])
    weights = solve(A, rhs)+[box(1)]
    print("small" if small else "large", "signs", "".join(w.sign() for w in weights))
    # Evaluate the original vectors and derivative at the intended slope.
    X = slots[2]
    t = X.sqrt()
    U, V, speed = box(0), box(0), box(0)
    for b, w in zip(shifts, weights):
        z = w/(X+b).sqrt()
        U, V = U+z*t, V-z*b
        speed = speed+z*b/(X+b)
    errors = [U-(1-X*X)/(1+X*X), V] if small else [U, V-2*X/(1+X*X)]
    print("  block residual bits", [e.error_bits() for e in errors])
    assert min(e.error_bits() for e in errors) >= 200
    return U, V, speed, list(zip(shifts, weights))


def certify_crop(X, terms):
    # Rational endpoints available from bisection of the input. Certify a
    # single crossing for this stroke and regularity of all guarded strokes.
    t = X.sqrt()
    for bits in range(32, 4001, 32):
        step = 1 << (BITS-bits)
        j = t.lo//step
        arc = I(j*step, (j+1)*step)
        assert arc.lo < t.lo and t.hi < arc.hi
        x, y, speed, bound = [box(0)]*4
        for b, w in terms:
            d = arc*arc+b
            z = w/d.sqrt()
            x, y = x+arc*z, y-b*z
            r = z*b/d
            speed = speed+r
            bound += I(0, max(-r.lo, r.hi))
        if speed.lo > 0 and (x+arc*y).lo > 0:
            factor = 1+arc*arc
            cost = bound*factor*factor.sqrt()
            power = max(0, cost.hi.bit_length()-BITS)
            assert cost.hi < B << power
            print("  slope window [j,j+1] / 2^%d, j=floor(2^%d sqrt(X))" % (bits,bits))
            print("  guard radius 2^%d" % power)
            return
    raise AssertionError("crop not certified")


def main():
    slots = [root(j) for j in [-8, -4, 0, 4, 8]]
    X = slots[2]
    assert 0 < X.lo < X.hi < B
    u, v, r, first = block(True, slots)
    a, b, s, second = block(False, slots)
    x, y = u+a, v+b
    derivative = 2*(r+s)*(x+X.sqrt()*y)
    print("derivative of squared norm wrt t", derivative.sign())
    residuals = [x*x+y*y-1, y/(1+x)-X]
    print("circle and recovery residual bits", [e.error_bits() for e in residuals])
    assert min(e.error_bits() for e in residuals) >= 200
    certify_crop(X, first+second)


if __name__ == "__main__":
    main()
