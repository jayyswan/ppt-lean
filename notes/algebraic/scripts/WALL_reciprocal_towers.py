"""Exact controls for Wall-Reciprocal-Towers.md, section 2 (design-first tower families).

The family (Ampleness Lemma 1, read in the forward direction):

    F(s) = c + a s^2 + b s^3 + sum_j d_j Y_j(s),
    Y_j(s) = (p_j s - p_j^2 - q2_j) / sqrt(Q_j(s)),   Q_j(s) = (s - p_j)^2 + q2_j,  q2_j > 0.

G(s) = prod over sign vectors of F (cleared by prod_j Q_j^(2^(k-1))) is a polynomial of degree
(k+3) 2^k (or k 2^k when a = b = 0).  Every real root of G is in P by Ampleness Lemma 1.

Checks (all exact, or exact mod p):
  1. degree and leading coefficient of G;
  2. squarefree, irreducible over Q, and Frobenius cycle types proving Gal = S_N;
  3. the witness formula w_j = l_j(s) * dG/dc / dG/dd_j  (mod G):  w_j^2 = Q_j and F(w) = 0 mod G;
  4. the number of real roots;
  5. the rank of the Jacobian of the coefficient map mod p (dimension of the family image),
     for the full family, for the pure reciprocal family a = b = 0 with general forms, and for the
     even subfamily p_j = 0 (which is family (4) of Wall-Reciprocal-Sections after x = A + s^2).

Run:  python WALL_reciprocal_towers.py      (needs python-flint and sympy)
"""
from fractions import Fraction as Fr
import random
import sys

import flint
from flint import fmpq_poly, fmpz_poly, nmod_poly, fmpq
import sympy


# ---------- multiquadratic algebra over a polynomial ring -------------------------------------
# An element is a dict mask -> polynomial; bit j of mask means the factor r_j, with r_j^2 = Q_j.

def mq_mul(x, y, Qs, zero):
    out = {}
    for mx, px in x.items():
        for my, py in y.items():
            prod = px * py
            common = mx & my
            j = 0
            while common >> j:
                if (common >> j) & 1:
                    prod = prod * Qs[j]
                j += 1
            m = mx ^ my
            out[m] = out.get(m, zero) + prod
    return {m: p for m, p in out.items() if p != zero}


def mq_flip(x, j):
    return {m: (-p if (m >> j) & 1 else p) for m, p in x.items()}


def mq_norm(x, k, Qs, zero):
    for j in reversed(range(k)):
        x = mq_mul(x, mq_flip(x, j), Qs, zero)
    assert set(x.keys()) <= {0}
    return x.get(0, zero)


def build_x(params, k, P, one):
    """x = (c + a s^2 + b s^3) prod r_j + sum_j d_j l_j prod_{i != j} r_i, coefficients via P()."""
    c, a, b, d, p, q2 = params
    s = P([0, 1])
    base = P([c]) + P([a]) * s * s + P([b]) * s * s * s
    full = (1 << k) - 1
    x = {full: base}
    for j in range(k):
        lj = P([p[j]]) * s - P([p[j] * p[j] + q2[j]])
        m = full ^ (1 << j)
        x[m] = x.get(m, P([0])) + P([d[j]]) * lj
    Qs = [(s - P([p[j]])) ** 2 + P([q2[j]]) for j in range(k)]
    return x, Qs


def norm_poly(params, k, P):
    x, Qs = build_x(params, k, P, P([1]))
    return mq_norm(x, k, Qs, P([0])), Qs


# ---------- dual numbers for exact derivatives -------------------------------------------------

class Dual:
    """a + e*b with e^2 = 0, a and b polynomials (any flint poly type)."""
    __slots__ = ("a", "b")

    def __init__(self, a, b):
        self.a, self.b = a, b

    def __add__(self, o):
        return Dual(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        return Dual(self.a - o.a, self.b - o.b)

    def __neg__(self):
        return Dual(-self.a, -self.b)

    def __mul__(self, o):
        return Dual(self.a * o.a, self.a * o.b + self.b * o.a)

    def __pow__(self, n):
        r = Dual(self.a ** 0, self.a * 0)
        for _ in range(n):
            r = r * self
        return r

    def __eq__(self, o):
        return self.a == o.a and self.b == o.b

    def __ne__(self, o):
        return not self == o


def dual_factory(base_ctor, direction):
    """direction: dict param_index -> 1 marks which scalar parameter carries e."""
    def ctor(coeffs):
        # coeffs is a list of scalars, or tagged scalars (value, tag)
        a_list, b_list = [], []
        for cf in coeffs:
            if isinstance(cf, tuple):
                v, tag = cf
                a_list.append(v)
                b_list.append(1 if tag in direction else 0)
            else:
                a_list.append(cf)
                b_list.append(0)
        return Dual(base_ctor(a_list), base_ctor(b_list))
    return ctor


def tagged(params):
    """Attach a tag (name) to every scalar parameter so dual_factory can perturb one of them."""
    c, a, b, d, p, q2 = params
    k = len(d)
    return ((c, "c"), (a, "a"), (b, "b"),
            [(d[j], ("d", j)) for j in range(k)],
            [(p[j], ("p", j)) for j in range(k)],
            [(q2[j], ("q", j)) for j in range(k)])


def build_x_tagged(tparams, k, P):
    c, a, b, d, p, q2 = tparams
    s = P([0, 1])

    base = P([c]) + P([a]) * s * s + P([b]) * s * s * s
    full = (1 << k) - 1
    x = {full: base}
    Qs = []
    for j in range(k):
        pj = P([p[j]])
        q2j = P([q2[j]])
        lj = pj * s - pj * pj - q2j
        m = full ^ (1 << j)
        x[m] = P([d[j]]) * lj
        Qs.append((s - pj) * (s - pj) + q2j)
    return x, Qs


def derivative_of_norm(params, k, base_ctor, tag):
    P = dual_factory(base_ctor, {tag})
    x, Qs = build_x_tagged(tagged(params), k, P)
    zero = P([0])
    G = mq_norm(x, k, Qs, zero)
    return G.a, G.b


# ---------- helpers ----------------------------------------------------------------------------

def cycle_type_mod_p(f_int, p):
    """Squarefree factorisation degrees of f mod p, or None if not squarefree mod p."""
    g = nmod_poly([int(c) % p for c in f_int.coeffs()], p)
    if g.degree() != f_int.degree():
        return None
    if g.gcd(g.derivative()).degree() > 0:
        return None
    _, facs = g.factor()
    degs = sorted(fac.degree() for fac, e in facs)
    return degs


def certify_SN(f_int, N, maxp=20000):
    """Find primes giving an N-cycle, an (N-1)-cycle with a fixed point, and a cycle type whose
    odd power is a transposition (one 2-cycle, all other cycles odd).  Together: 2-transitive group
    containing a transposition, hence S_N."""
    found = {}
    for p in sympy.primerange(3, maxp):
        ct = cycle_type_mod_p(f_int, p)
        if ct is None:
            continue
        if "N" not in found and ct == [N]:
            found["N"] = (p, ct)
        if "N-1" not in found and ct == [1, N - 1]:
            found["N-1"] = (p, ct)
        if "tr" not in found and ct.count(2) == 1 and all(e % 2 == 1 for e in ct if e != 2):
            found["tr"] = (p, ct)
        if len(found) == 3:
            return found
    return found


def to_int_poly(G):
    return G.numer()


def real_root_count(f_int):
    x = sympy.Symbol("x")
    poly = sympy.Poly([int(c) for c in reversed(f_int.coeffs())], x)
    return poly.count_roots()


def run_instance(name, params, k, with_base=True):
    c, a, b, d, p, q2 = params
    G, Qs = norm_poly(params, k, lambda cs: fmpq_poly([fmpq(Fr(v).numerator, Fr(v).denominator) for v in cs]))
    N = (k + 3) * 2 ** k if with_base else k * 2 ** k
    lead_expected = Fr(b) ** (2 ** k) if with_base else None
    print(f"--- {name}: k={k}, expected degree {N}")
    assert G.degree() == N, (G.degree(), N)
    if with_base:
        lc = G.coeffs()[-1]
        assert Fr(int(lc.p), int(lc.q)) == lead_expected
    f = to_int_poly(G)
    # squarefree and irreducible
    assert f.gcd(f.derivative()).degree() == 0, "not squarefree"
    cont, facs = f.factor()
    assert len(facs) == 1 and facs[0][1] == 1, "not irreducible"
    print("  degree, leading coefficient, squarefree, irreducible: ok")
    cert = certify_SN(f, N)
    assert len(cert) == 3, cert
    print("  S_N Frobenius certificate:", {k_: v for k_, v in cert.items()})
    # witness formula
    qctor = lambda cs: fmpq_poly([fmpq(Fr(v).numerator, Fr(v).denominator) for v in cs])
    G0, dGc = derivative_of_norm(params, k, qctor, "c")
    assert G0 == G
    s = fmpq_poly([0, 1])
    lhs_terms = qctor([c]) + qctor([a]) * s * s + qctor([b]) * s * s * s
    total = lhs_terms
    for j in range(k):
        _, dGd = derivative_of_norm(params, k, qctor, ("d", j))
        # w_j = l_j * dG/dc / dG/dd_j  mod G
        g, inv, _ = xgcd_mod(dGd, G)
        lj = qctor([p[j]]) * s - qctor([p[j] * p[j] + q2[j]])
        wj = (lj * dGc * inv) % G
        assert (wj * wj - Qs[j]) % G == 0, "w_j^2 != Q_j mod G"
        # F = c + a s^2 + b s^3 + sum d_j l_j / w_j : check via l_j/w_j = dG/dd_j / dG/dc
        g2, invc, _ = xgcd_mod(dGc, G)
        total = total + qctor([d[j]]) * ((dGd * invc) % G)
    assert total % G == 0, "signed relation fails mod G"
    print("  witness formula: w_j^2 = Q_j and F(w) = 0 modulo G: ok")
    print("  real roots:", real_root_count(f), "of", N)
    return f


def xgcd_mod(u, G):
    """Inverse of u modulo G over Q (asserts u is a unit)."""
    # extended Euclid with fmpq_poly
    r0, r1 = G, u % G
    s0, s1 = fmpq_poly([0]), fmpq_poly([1])
    while r1 != 0:
        qt = r0 // r1
        r0, r1 = r1, r0 - qt * r1
        s0, s1 = s1, s0 - qt * s1
    assert r0.degree() == 0, "not a unit modulo G"
    inv = s0 * fmpq_poly([1 / r0.coeffs()[0]])
    return r0, inv % G, None


def jacobian_rank(k, prime, family, seed):
    """Rank over F_p of the Jacobian of (params) -> coefficients of G at a random point."""
    rnd = random.Random(seed)
    rv = lambda: rnd.randrange(1, prime)
    c, a, b = rv(), rv(), rv()
    d = [rv() for _ in range(k)]
    p = [rv() for _ in range(k)]
    q2 = [rv() for _ in range(k)]
    tags = ["c"] + [("d", j) for j in range(k)] + [("q", j) for j in range(k)]
    if family == "full":
        tags += ["a", "b"] + [("p", j) for j in range(k)]
    elif family == "pure":       # a = b = 0, general forms
        a = b = 0
        tags += [("p", j) for j in range(k)]
    elif family == "even":       # a = b = 0, p_j = 0: family (4) after x = A + s^2
        a = b = 0
        p = [0] * k
    params = (c, a, b, d, p, q2)
    ctor = lambda cs: nmod_poly([int(v) % prime for v in cs], prime)
    rows = []
    deg = None
    for t in tags:
        G0, dG = derivative_of_norm(params, k, ctor, t)
        deg = G0.degree()
        rows.append([int(dG[i]) for i in range(deg + 1)])
    M = flint.nmod_mat(rows, prime)
    return M.rank(), len(tags), deg


def main():
    # Instance 1: k = 2, full family, degree 20.
    run_instance("full family", (1, 2, 1, [3, -5], [1, -2], [2, 3]), 2, True)
    # Instance 2: k = 3, full family, degree 48.
    run_instance("full family", (1, -3, 1, [2, -7, 5], [1, -1, 3], [1, 2, 5]), 3, True)
    # Instance 3: k = 3, pure reciprocal with general (non-even) forms, degree 24.
    run_instance("pure, general forms", (1, 0, 0, [2, -3, 5], [1, -2, 3], [1, 2, 3]), 3, False)

    print("--- Jacobian ranks of the coefficient map (mod p), expected: full 3k+3, pure 3k+1, even 2k+1")
    for k in (2, 3, 4):
        for fam in ("full", "pure", "even"):
            r, n, deg = jacobian_rank(k, 1000003, fam, seed=17 * k + len(fam))
            print(f"  k={k} {fam:5s}: degree {deg:3d}, parameters {n:2d}, rank {r}")
            exp = {"full": 3 * k + 3, "pure": 3 * k + 1, "even": 2 * k + 1}[fam]
            assert r == exp, (k, fam, r, exp)
    print("All checks passed.")


if __name__ == "__main__":
    main()
