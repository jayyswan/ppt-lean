"""Humbert class search: s in a small field F with u*(s - theta) in F^x (FK)^x2.

f = x^5 - 5x^3 + x^2 + 3x - 1 (totally real S5, disc 24217), K = Q(theta).
Sieve: at a degree-1 prime P of F over p, with roots rho_i of f mod p, a hit forces
chi_p(u(rho_i) * (s_P - rho_i)) to be the same for every i (the rational factor r drops out).
Survivors are written out for an exact PARI check (HU_verify.gp).

Usage: py HU_search.py <field> <bound> <ucase>
  field: Q | q<d> (real quadratic Q(sqrt d)) | c<m> (pure cubic Q(cbrt m), one real place)
  ucase: pair (u = (-1-theta)(2-theta)) | conj (u = theta^2 + 1) | ctrl (u = -1-theta, hit s=-1) | prod:s1,s2
"""
import sys
import numpy as np
from math import gcd

F_COEF = [1, 0, -5, 1, 3, -1]          # x^5 ... const
ROOTS = np.sort(np.roots(F_COEF).real)  # theta_1 < ... < theta_5


def fval(x, p):
    r = 0
    for c in F_COEF:
        r = (r * x + c) % p
    return r


def u_factors(ucase):
    """'pair' | 'ctrl' | 'conj' | 'prod:s1,s2,...' (u = prod (s_j - theta), s_j rational)."""
    from fractions import Fraction
    if ucase == "pair":
        return [Fraction(-1), Fraction(2)]
    if ucase == "ctrl":
        return [Fraction(-1)]
    if ucase.startswith("prod:"):
        return [Fraction(t) for t in ucase[5:].split(",")]
    return None


def u_mod(rho, p, ucase):
    fs = u_factors(ucase)
    if fs is None:
        return (rho * rho + 1) % p
    r = 1
    for q in fs:
        r = r * (q.numerator - q.denominator * rho) % p   # denominators are F^x factors
    return r


def u_real(th, ucase):
    fs = u_factors(ucase)
    if fs is None:
        return th * th + 1
    r = 1
    for q in fs:
        r = r * (float(q) - th)
    return r


def admissible(sv, ucase):
    """True where u_i (s - theta_i) has constant sign over i (vectorised over s)."""
    signs = np.stack([np.sign(u_real(t, ucase) * (sv - t)) for t in ROOTS])
    return np.all(signs == signs[0], axis=0)


def primes_upto(n):
    s = np.ones(n + 1, bool); s[:2] = False
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = False
    return np.nonzero(s)[0]


def field_embeddings(field, p):
    """Images of the generator of F in F_p at degree-1 primes."""
    if field == "Q":
        return [None]
    if field[0] == "q":
        d = int(field[1:]) % p
        return [x for x in range(p) if (x * x - d) % p == 0]
    m = int(field[1:]) % p
    return [x for x in range(p) if (x * x * x - m) % p == 0]


def prime_data(field, ucase, pmax=6000):
    out = []
    for p in primes_upto(pmax):
        p = int(p)
        if p < 7 or 24217 % p == 0:
            continue
        rts = [x for x in range(p) if fval(x, p) == 0]
        if len(rts) < 3:
            continue
        embs = field_embeddings(field, p)
        if not embs:
            continue
        us = [u_mod(r, p, ucase) for r in rts]
        if any(x == 0 for x in us):
            continue
        qr = np.zeros(p, np.int8)
        qr[(np.arange(1, p) ** 2) % p] = 1
        chi = np.where(qr == 1, 1, -1).astype(np.int8)
        chi[0] = 0
        for e in embs:
            out.append((len(rts), p, e, rts, us, chi))
    out.sort(key=lambda t: -t[0])
    return out


def sieve(cols, gen_val, pdata, keep=40):
    """cols: dict of integer arrays describing s; gen_val(p, e) -> (num mod p) array of s_P - rho
    expressed through callable value(rho)."""
    alive = np.ones(len(next(iter(cols.values()))), bool)
    for (_, p, e, rts, us, chi) in pdata[:keep]:
        idx = np.nonzero(alive)[0]
        if len(idx) == 0:
            break
        ref = None
        ok = np.ones(len(idx), bool)
        for r, uu in zip(rts, us):
            v = gen_val(p, e, r, {k: c[idx] for k, c in cols.items()})
            ch = chi[(uu * v) % p]
            if ref is None:
                ref = ch.copy()
            else:
                both = (ch != 0) & (ref != 0)
                ok &= ~both | (ch == ref)
                ref = np.where(ref == 0, ch, ref)
        alive[idx[~ok]] = False
    return alive


def run(field, bound, ucase):
    pdata = prime_data(field, ucase)
    hits = []
    if field == "Q":
        # s = a/b, element a - b*theta
        for b in range(1, bound + 1):
            a = np.arange(-6 * b, 6 * b + 1)
            a = a[np.gcd(a, b) == 1]
            a = a[admissible(a / b, ucase)]
            if len(a) == 0:
                continue
            cols = {"a": a, "b": np.full(len(a), b)}
            g = lambda p, e, r, c: (c["a"] - c["b"] * r) % p
            al = sieve(cols, g, pdata)
            hits += [(int(x), b) for x in a[al]]
    elif field[0] == "q":
        d = int(field[1:]); sd = d ** 0.5
        # s = (a + b sqrt d)/c, element a + b sqrt d - c theta; both real places admissible
        for c in range(1, bound + 1):
            bmax = int(6 * c / sd) + 1
            A, B = np.meshgrid(np.arange(-6 * c, 6 * c + 1), np.arange(1, bmax + 1))
            A, B = A.ravel(), B.ravel()
            m = admissible((A + B * sd) / c, ucase) & admissible((A - B * sd) / c, ucase)
            A, B = A[m], B[m]
            g3 = np.gcd(np.gcd(A, B), c)
            A, B = A[g3 == 1], B[g3 == 1]
            if len(A) == 0:
                continue
            cols = {"a": A, "b": B, "c": np.full(len(A), c)}
            g = lambda p, e, r, k: (k["a"] + k["b"] * e - k["c"] * r) % p
            al = sieve(cols, g, pdata)
            hits += [(int(x), int(y), c) for x, y in zip(A[al], B[al])]
    else:
        mm = int(field[1:]); al3 = mm ** (1 / 3)
        H = bound
        rng = np.arange(-H, H + 1)
        A, B, C = [x.ravel() for x in np.meshgrid(rng, rng, rng)]
        for e_ in range(1, H + 1):
            s = (A + B * al3 + C * al3 ** 2) / e_
            m = admissible(s, ucase) & ((B != 0) | (C != 0))
            AA, BB, CC = A[m], B[m], C[m]
            g4 = np.gcd(np.gcd(np.gcd(AA, BB), CC), e_)
            AA, BB, CC = AA[g4 == 1], BB[g4 == 1], CC[g4 == 1]
            if len(AA) == 0:
                continue
            cols = {"a": AA, "b": BB, "c": CC, "e": np.full(len(AA), e_)}
            g = lambda p, e, r, k: (k["a"] + k["b"] * e + k["c"] * e * e - k["e"] * r) % p
            al = sieve(cols, g, pdata)
            hits += [(int(x), int(y), int(z), e_) for x, y, z in zip(AA[al], BB[al], CC[al])]
    return pdata, hits


if __name__ == "__main__":
    field, bound, ucase = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    pdata, hits = run(field, bound, ucase)
    print(f"# field={field} bound={bound} u={ucase} sieve primes used={min(40, len(pdata))}"
          f" (of {len(pdata)}) theta={np.round(ROOTS, 4).tolist()}")
    print(f"# survivors: {len(hits)}")
    for h in hits[:200]:
        print(" ".join(map(str, h)))
