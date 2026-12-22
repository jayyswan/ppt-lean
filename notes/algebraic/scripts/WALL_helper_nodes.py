"""Exact checks for Wall-Helper-Nodes.md (python-flint, about a minute).

Setting: Elliptic Shifts (6) in a FAMILY over the lambda-line. The generator
moves, Y_i(lambda) = s_i(lambda)^2 with s_i polynomials of degree f, and
a = u(lambda)^(2k) with u a polynomial of degree m > f (so m_eff = m - f).
The helper curve Gamma' is {G_a(Z; Y(lambda)) = 0}, a degree-k cover of the
lambda-line. Over Qbar the n coordinates s_i are independent, so random
rational s_i test the geometry (genus, singularities) of a general family.

Checks:
 (1) local intersection number at a base point of the pencil
     {a - u^(2k) = c}: two members meet with multiplicity 4 k^2 e where Y is
     regular, and 4 k^2 e + 2 k^2 f in the rescaled chart over a pole of Y
     (Wall-Helper-Nodes Lemma 1; globally Gamma'^2 = 2k^2(2m - f));
 (2) generic genus formula (Prop. 3): for random families the Z-discriminant
     of G has degree 6k(k-1)m, a simple part of degree 2km(n+p+k-3) and a
     square part of degree 2kmr (the zeros of h, which are not branch
     points). Hence g(Gamma') = 1 - k + km(n+p+k-3), independent of f, and
     Gamma' has no singular point off the base points;
 (3) consistency with Theorem H: on these node-free families the projective
     test (T2) fails over Qbar; certificate = two F_q-points of Gamma' where
     (Y_i - Z)(Y_1 - Z) has different quadratic characters.
"""
import random
from flint import fmpq, fmpq_poly, fmpq_mpoly_ctx, fmpz_mod_poly_ctx, fmpz

random.seed(20261222)

ctx = fmpq_mpoly_ctx.get(("Z", "L"), "lex")
Zm, Lm = ctx.gens()


def to_m(coeffs):
    """coeffs[j] = fmpq_poly in L, coefficient of Z^j -> fmpq_mpoly."""
    out = ctx.from_dict({})
    for j, c in enumerate(coeffs):
        for i, ci in enumerate(c.coeffs()):
            if ci != 0:
                out += ci * Zm**j * Lm**i
    return out


def pmul(A, B):
    out = [fmpq_poly(0)] * (len(A) + len(B) - 1)
    for i, a in enumerate(A):
        if a == 0:
            continue
        for j, b in enumerate(B):
            out[i + j] = out[i + j] + a * b
    return out


def family(n, k, f, m, rng=7):
    p = n % 2
    r = k - (n + 1) // 2
    assert r >= 0 and m > f
    # distinct |leading coefficients|: no two Y_i collide at lambda = infinity,
    # and no s_i = +-s_j identically (which would make D a square factor).
    leads = random.sample(range(1, 4 * n), n)
    s = [fmpq_poly([random.randint(-rng, rng) for _ in range(f)] + [random.choice([1, -1]) * leads[i]])
         for i in range(n)]
    u = fmpq_poly([random.randint(-rng, rng) for _ in range(m)] + [random.choice([1, 2, -1])])
    Y = [si * si for si in s]
    D = [fmpq_poly(1)]
    for y in Y:
        D = pmul(D, [-y, fmpq_poly(1)])
    h = [fmpq_poly(1)]
    for j in range(1, r + 1):
        h = pmul(h, [fmpq_poly(-j), fmpq_poly(1)])
    H = pmul(h, h)
    if p:
        H = [fmpq_poly(0)] + H
    P = pmul(D, H)
    assert len(P) == 2 * k + 1
    # R_* : monic degree k, R_*^2 = P in degrees 2k..k
    R = [fmpq_poly(0)] * k + [fmpq_poly(1)]
    for d in range(2 * k - 1, k - 1, -1):
        j = d - k
        cur = pmul(R, R)[d]
        R[j] = (P[d] - cur) / 2
    RR = pmul(R, R)
    E = [RR[i] - P[i] for i in range(k)]
    assert E[k - 1] != 0, "H1 fails generically?"
    a = u ** (2 * k)
    G = [E[i] + a * R[i] for i in range(k)] + [a * R[k]]
    G[0] = G[0] + a * a / 4
    return dict(n=n, k=k, p=p, r=r, f=f, m=m, s=s, u=u, Y=Y, R=R, E=E, h=h, G=G, a=a)


def check_base_point(k, e):
    """ord_x Res_w(f_c, f_c') for f_c = x^(2ke) - w^k (1 + c x^(2ke))."""
    c2 = fmpq_mpoly_ctx.get(("w", "x"), "lex")
    w, x = c2.gens()
    fc = x**(2 * k * e) - w**k * (1 + 3 * x**(2 * k * e))
    fd = x**(2 * k * e) - w**k * (1 + 5 * x**(2 * k * e))
    res = fc.resultant(fd, "w")
    ords = [mon[1] for mon in res.monoms()]
    return min(ords)


def check_rescaled_base_point(k, e, f):
    """Base point over a pole of Y (s has a pole of order f, u of order e+f),
    in the rescaled chart Z = W/x^(2f): members F_c = x^(2ke) - w^k (1 + c x^(2ke+2fk)).
    Expected ord_x Res_w(F_c, F_c') = 4 k^2 e + 2 k^2 f."""
    c2 = fmpq_mpoly_ctx.get(("w", "x"), "lex")
    w, x = c2.gens()
    N = 2 * k * e + 2 * f * k
    fc = x**(2 * k * e) - w**k * (1 + 3 * x**N)
    fd = x**(2 * k * e) - w**k * (1 + 5 * x**N)
    res = fc.resultant(fd, "w")
    return min(mon[1] for mon in res.monoms())


def disc_structure(F):
    G = to_m(F["G"])
    disc = G.discriminant("Z")
    # univariate in L
    dd = {}
    for mon, c in zip(disc.monoms(), disc.coeffs()):
        assert mon[0] == 0
        dd[mon[1]] = c
    deg = max(dd)
    dpoly = fmpq_poly([dd.get(i, 0) for i in range(deg + 1)])
    content, fac = dpoly.factor_squarefree()
    mult = {}
    for g, e in fac:
        mult[e] = mult.get(e, 0) + g.degree()
    return dpoly, mult, G


def h_square_part(F):
    """prod_j (a + 2 R_*(j)) as a poly in L (zeros of h are j = 1..r)."""
    out = fmpq_poly(1)
    for j in range(1, F["r"] + 1):
        Rj = fmpq_poly(0)
        for i, c in enumerate(F["R"]):
            Rj = Rj + c * fmpq(j) ** i
        out = out * (F["a"] + 2 * Rj)
    return out


def legendre(x, q):
    x %= q
    if x == 0:
        return 0
    return 1 if pow(x, (q - 1) // 2, q) == 1 else -1


def red(c, q):
    """fmpq -> residue mod q."""
    num, den = int(c.p), int(c.q)
    return num * pow(den, -1, q) % q


def t2_certificate(F, q, i=1):
    """Points (lam, Z0) of Gamma' over F_q with Y_i, Y_0 distinct units."""
    k = F["k"]
    seen = set()
    Fq = fmpz_mod_poly_ctx(q)
    for lam in range(q):
        coeffs = []
        for c in F["G"]:
            v = 0
            for cc in reversed(c.coeffs()):
                v = (v * lam + red(cc, q)) % q
            coeffs.append(v)
        if coeffs[-1] == 0:
            continue
        g = Fq(coeffs)
        if g.discriminant() == 0:
            continue
        Yv = []
        for y in F["Y"]:
            v = 0
            for cc in reversed(y.coeffs()):
                v = (v * lam + red(cc, q)) % q
            Yv.append(v)
        for z0 in g.roots():
            z0 = int(z0[0])
            val = (Yv[i] - z0) * (Yv[0] - z0)
            ch = legendre(val, q)
            if ch:
                seen.add(ch)
        if seen == {1, -1}:
            return True
    return False


if __name__ == "__main__":
    print("(1) base point: ord_x Res = 4 k^2 e ?")
    for k in (3, 4, 5):
        for e in (1, 2):
            o = check_base_point(k, e)
            print(f"   k={k} e={e}: {o}  expected {4*k*k*e}", "ok" if o == 4 * k * k * e else "FAIL")
            assert o == 4 * k * k * e

    print("(1b) rescaled base point over a pole of Y: 4 k^2 e + 2 k^2 f ?")
    for k in (3, 5):
        for e in (1, 2):
            for f in (1, 2):
                o = check_rescaled_base_point(k, e, f)
                exp = 4 * k * k * e + 2 * k * k * f
                print(f"   k={k} e={e} f={f}: {o}  expected {exp}", "ok" if o == exp else "FAIL")
                assert o == exp

    print("(2)+(3) random families")
    cases = [(9, 5, 1, 2), (9, 5, 2, 3), (10, 5, 1, 2), (10, 5, 1, 3), (12, 7, 1, 2), (11, 6, 1, 2)]
    for (n, k, f, m) in cases:
        F = family(n, k, f, m)
        p, r = F["p"], F["r"]
        dpoly, mult, G = disc_structure(F)
        exp_deg = 6 * k * (k - 1) * m
        exp_simple = 2 * k * m * (n + p + k - 3)
        exp_sq = 2 * k * m * r
        hs = h_square_part(F)
        sq_ok = True
        if r:
            sq_ok = (dpoly % (hs * hs) == 0) and hs.degree() == exp_sq
        irr = len(G.factor()[1]) == 1
        g = 1 - k + k * m * (n + p + k - 3)
        print(f"   n={n} k={k} p={p} r={r} f={f} m={m}: deg disc {dpoly.degree()} (exp {exp_deg}); "
              f"multiplicities {mult} (exp {{1: {exp_simple}" + (f", 2: {exp_sq}" if r else "") + "}); "
              f"h-square divides: {sq_ok}; G irreducible: {irr}; genus {g}")
        assert dpoly.degree() == exp_deg
        assert mult.get(1, 0) == exp_simple and mult.get(2, 0) == exp_sq
        assert set(mult) <= {1, 2} and sq_ok and irr
        cert = any(t2_certificate(F, q) for q in (101, 103, 107))
        print(f"      (T2) fails over Qbar (two F_q-points with opposite characters): {cert}")
        assert cert
    print("all checks passed")
