"""Check the real certificate in Nonic-five-cubic.md, using only Python 3.

Every endpoint is an integer multiple of 10^-36. Operations round outwards.
The displayed decimal summaries have no role in the tests.
"""
from fractions import Fraction
from itertools import permutations

S = 10**36


class I:
    def __init__(self, lower, upper):
        self.lo, self.hi = lower, upper

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __add__(self, b):
        b = iv(b)
        return I(self.lo + b.lo, self.hi + b.hi)

    __radd__ = __add__

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return (-self) + b

    def __mul__(self, b):
        b = iv(b)
        p = (self.lo*b.lo, self.lo*b.hi, self.hi*b.lo, self.hi*b.hi)
        return I(min(p)//S, -(-max(p)//S))

    __rmul__ = __mul__

    def inv(self):
        assert self.lo*self.hi > 0
        return I(S*S//self.hi, -(-S*S//self.lo))

    def bound(self):
        return max(abs(self.lo), abs(self.hi))

    def nonzero(self):
        return self.lo*self.hi > 0

    def __repr__(self):
        return f"[{self.lo/S:.10g}, {self.hi/S:.10g}]"


def iv(x):
    if isinstance(x, I):
        return x
    assert isinstance(x, (int, str, Fraction))
    a = Fraction(x)*S
    return I(a.__floor__(), a.__ceil__())


# A = R^5 x C^2. Functions work on 9 real coordinates.
def mul(x, y):
    w = [a*b for a, b in zip(x, y)]
    for i in (5, 7):
        w[i] -= w[i+1]
        w[i+1] = x[i]*y[i+1] + x[i+1]*y[i]
    return w


def inverse(x):
    w = [a.inv() for a in x[:5]]
    for i in (5, 7):
        h = (x[i]*x[i] + x[i+1]*x[i+1]).inv()
        w += [x[i]*h, -x[i+1]*h]
    return w


def plus(x, y):
    return [a+b for a, b in zip(x, y)]


def scale(x, t):
    return [a*t for a in x]


one = list(map(iv, [1, 1, 1, 1, 1, 1, 0, 1, 0]))


def tr(x, *args):
    for y in args:
        x = mul(x, y)
    return sum(x[:5]) + 2*(x[5]+x[7])


def unpack(v):
    x, y, z, t, d = v[:9], v[9:18], v[18:27], v[27], v[28:]
    u = plus(x, scale(one, -1))
    return x, y, z, t, d, u, plus(z, scale(u, t)), inverse(x)


def system(v):
    """Return equations and their 37 partial derivatives by the product rule."""
    x, y, z, t, d, u, w, h = unpack(v)
    f, jac = [], []

    def row(value, *terms):
        f.append(value)
        r = [iv(0)]*len(v)
        for j, vec in terms:
            if j == 27:
                r[j] += vec
            else:
                for i, weight in enumerate((1, 1, 1, 1, 1, 2, -2, 2, -2)):
                    r[j+i] += weight*vec[i]
        jac.append(r)

    row(tr(x)-9, (0, one))
    row(tr(x,x)-9, (0, scale(x, 2)))
    row(tr(x,x,x)-9, (0, scale(mul(x,x), 3)))
    row(tr(h)-9, (0, scale(mul(h,h), -1)))
    vectors = [(9,y), (18,z)]
    if d:
        vectors.append((28,d))
    for j, a in vectors:
        row(tr(a), (j, one))
        row(tr(x,x,a), (0, scale(mul(x,a), 2)), (j, mul(x,x)))
        row(tr(x,a,a), (0, mul(a,a)), (j, scale(mul(x,a), 2)))
    pairs = [(y,z,9,18)]
    if d:
        pairs.extend([(y,d,9,28), (z,d,18,28)])
    else:
        # The singular section imposes Tr(y^2/x) = Tr(y^4/x) = 0.
        a = mul(y,h)
        b = mul(y,a)
        row(tr(b), (0, scale(mul(a,a), -1)), (9, scale(a,2)))
        row(tr(y,y,b), (0, scale(mul(b,b), -1)), (9, scale(mul(y,b),4)))
    for a, b, j, k in pairs:
        row(tr(x,a,b), (0, mul(a,b)), (j, mul(x,b)), (k, mul(x,a)))
    for a, b, j, k in ((y,z,9,18), (z,y,18,9)):
        row(tr(a,a,a), (j, scale(mul(a,a), 3)))
        row(tr(a,a,b), (j, scale(mul(a,b), 2)), (k, mul(a,a)))
    for n, a in ((2,w), (4,mul(w,mul(w,w)))):
        row(tr(a,w), (0, scale(a,n*t)), (18, scale(a,n)), (27,n*tr(a,u)))
    return f, jac


def inverse_matrix(m):
    n = len(m)
    rows = [[Fraction(a.lo+a.hi, 2*S) for a in r] +
            [Fraction(int(i == j)) for j in range(n)] for i, r in enumerate(m)]
    for i in range(n):
        k = next(k for k in range(i, n) if rows[k][i])
        rows[i], rows[k] = rows[k], rows[i]
        rows[i] = [a/rows[i][i] for a in rows[i]]
        for k in range(n):
            if k != i:
                rows[k] = [a-rows[k][i]*b for a, b in zip(rows[k], rows[i])]
    return [[iv(a) for a in r[n:]] for r in rows]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


center = list(map(iv, """
0.1007689074121185358615821669 1.9489928292380072 1.0747035919272703
-1.077906079053776375570627658 -0.4336020747909216 2.858216841291999266525827760
0.8352966132092338240291685885 0.8353045713416517033286949853 -2.612703687712115432217859651
0.34119545075937113 0.5244976242045847 0.3658687295211861
-0.4154299853210679218876824339 0.2202044072360688314058521242 0.1178976612692909011247871750
0.7933860401027080228321012224 -0.6360657744693623208838720202 -0.453447890358974
0.3239282110687522 0.02108644043584573393098169369 -0.8884378997921744320593549917
0.8565392340698588 0.4180130977816991 -0.04198874302188476611365422123
0.2897814389154859577339742873 -0.3235757987601059348221591297 -0.08044830918584509659972515024
0.2499722390035271141142670236 -0.036737560462958424 0.7695559421574589
-0.2871957191886014 0.3229904024246685 -1.3117639957808533
0.1342826728674825615650785012 0.1695578164272276635683847709 0.1372927925576603004349214988
-0.1631660428436870545255924411
""".split()))
active = [0,5,14,23,33,7,15,27,24,34,25,20,16,35,36,8,26,6,12,19,3,13]


singular_center = list(map(iv, """
0.8905714610427328 0.038803302287220016 1.5785738910485765
-0.054259529841751766 -0.9512050659078306 2.8047395378600233
-0.6415074484465679 0.944018432825503 2.4378945493657116
0.2771008115583566 -0.21977881256401044 0.5534513205276445
0.18052324569996792 -0.37843089005581776 0.3234636269953905
-0.7787145669884964 -0.5298964645784608 0.6332377995662641
-0.8567056092138768 0.3138592983633581 0.19935193396285664
0.6058408463377218 0.7213694114616003 -0.14114865946955266
-0.3102425742301659 -0.35070928098627735 -0.034918316239814215
0.32615659705899774
""".split()))
singular_active = [1,5,14,23,7,10,15,24,27,25,16,18,8,6,26,9,0,12,20]


def certify(center, active):
    assert len(set(active)) == len(active) and max(active) < len(center)
    rad = S//10**11
    box = [a+I(-rad, rad) if j in active else a for j, a in enumerate(center)]
    f, j0 = system(center)
    _, jb = system(box)
    assert len(f) == len(active)
    b = inverse_matrix([[r[j] for j in active] for r in j0])
    error = max(dot(r, f).bound() for r in b)
    columns = [[r[j] for r in jb] for j in active]
    lip = max(sum((dot(r, c)-int(i == j)).bound() for j, c in enumerate(columns))
              for i, r in enumerate(b))
    print("Newton displacement <=", error/S, "Lipschitz <=", lip/S)
    assert lip < S and S*error + lip*rad < S*rad
    return box


def det(m):
    total = iv(0)
    for p in permutations(range(len(m))):
        term = iv(1)
        for i, j in enumerate(p):
            term *= m[i][j]
            if sum(k > j for k in p[:i]) % 2:
                term = -term
        total += term
    return total


def check(v):
    x, y, z, _, d, u, w, h = unpack(v)
    r = plus(h, scale(x, -1))
    assert all(a.nonzero() for a in x[:5]) and sum(a.hi < 0 for a in x[:5]) == 2
    # Smooth trace intersection and simple reciprocal crossing.
    assert det([a[:3] for a in (one, u, mul(u,u))]).nonzero()
    assert tr(h,h,u).nonzero()
    extra = d if d else mul(y,mul(y,h))
    assert det([a[:4] for a in (y,z,r,extra)]).nonzero()
    g = [u,y,z]
    assert det([[tr(a,b) for b in g] for a in g]).nonzero()
    assert det([[tr(w,a) for a in (u,y)], [tr(w,w,w,a) for a in (u,y)]]).nonzero()
    assert all((w[i]-w[j]).nonzero() for i in range(5) for j in range(i))
    assert w[6].nonzero() and w[8].nonzero() and (w[5]-w[7]).nonzero()

    if not d:
        # Six constraints on y for fixed x. The first four rows of the
        # system concern x, rows 4:7 concern y, 10:12 the reciprocal
        # constraints, and row 13 is Tr(y^3).
        _, jac = system(v)
        m = [[jac[i][9+j] for j in (5,1,6,7,2,3)] for i in (4,5,6,10,11,13)]
        assert det(m).nonzero()
        # Line directions through y, varying z by r and y^2/x.
        normal = det([[tr(y,z,r), tr(y,z,extra)], [tr(z,z,r), tr(z,z,extra)]])
        print("Singular section direction determinant", normal)
        assert normal.nonzero()
        return

    # Simple line: the two normal binary quadrics have no common zero.
    def coeff(a):
        return tr(y,y,a), 2*tr(y,z,a), tr(z,z,a)

    a,b,c = coeff(r)
    e,f,g = coeff(d)
    res = (a*g-c*e)*(a*g-c*e)-(a*f-b*e)*(b*g-c*f)
    print("Normal resultant", res)
    assert res.nonzero()

    def pencil(k):
        l = plus(r, scale(d,k))
        a, b, c = tr(y,y,l), tr(y,z,l), tr(z,z,l)
        e, f, g = tr(y,l,l), tr(z,l,l), tr(l,l,l)
        minor = a*c-b*b
        return 4*g*minor-3*(a*f*f+c*e*e-2*b*e*f), minor

    for low, high in (("-405","-403"), ("-26.5","-26.3"), ("-12.1","-12.0"),
                      ("-.97","-.96"), ("1.44","1.45")):
        left, right = iv(low), iv(high)
        p, q = pencil(left)[0], pencil(right)[0]
        m = pencil(I(left.lo, right.hi))[1]
        print(low, high, "det x 12", p, q, "minor", m)
        assert (p*q).hi < 0 and m.hi < 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check(certify(center, active))
    check(certify(singular_center, singular_active))
    print("Certificate passed")
