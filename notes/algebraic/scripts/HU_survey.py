"""Survey: which sum classes [P1]+[P2] are hit by a single rational point?

f = x^5 - 5x^3 + x^2 + 3x - 1 (totally real S5), K = Q(theta).
The class of s = a/b is (a - b theta) in K^x / Q^x K^x2. It is recorded as a bit vector:
  for each completely split prime p (roots rho_0..rho_4, from HU_splitprimes.txt),
  bits chi_p(a - b rho_i) * chi_p(a - b rho_0) for i = 1..4;
  plus the real signs sign(s - theta_i) * sign(s - theta_1).
The rational factor drops out. The map is a homomorphism, so [P1]+[P2] is XOR.
A sum class is "hit" if some rational s of height <= H has the same vector. With 160 primes the
chance of an accidental match is ~2^-640; hits are re-checked exactly in PARI (HU_verify.gp).

Usage: py HU_survey.py <H> <base_den> <base_num>
"""
import sys
import numpy as np
from math import gcd

H = int(sys.argv[1]); BD = int(sys.argv[2]); BN = int(sys.argv[3])
THETA = np.sort(np.roots([1, 0, -5, 1, 3, -1]).real)
PR = []
for line in open("HU_splitprimes.txt"):
    t = line.split()
    if len(t) == 6 and t[0].isdigit():
        p = int(t[0]); rho = [int(z) for z in t[1:]]
        qr = np.zeros(p, np.int8); qr[(np.arange(1, p, dtype=np.int64) ** 2) % p] = 1
        PR.append((p, rho, qr))


def classes(a, b):
    """a, b int64 arrays -> (bool ok, packed class bytes per entry)."""
    bits = []; ok = np.ones(len(a), bool)
    s = a / b
    sg = [np.sign(s - t) for t in THETA]
    ok &= np.all(np.stack(sg) != 0, axis=0)
    for i in range(1, 5):
        bits.append(sg[i] != sg[0])
    for p, rho, qr in PR:
        v = [(a - b * r) % p for r in rho]
        for x in v:
            ok &= x != 0
        c0 = qr[v[0]]
        for i in range(1, 5):
            bits.append(qr[v[i]] != c0)
    B = np.packbits(np.stack(bits, axis=1), axis=1)
    return ok, B


def rationals(H, smax):
    out = []
    for b in range(1, H + 1):
        a = np.arange(-smax * b, smax * b + 1, dtype=np.int64)
        a = a[np.gcd(a, b) == 1]
        out.append(np.stack([a, np.full(len(a), b, np.int64)], axis=1))
    return np.concatenate(out)


big = rationals(H, 20)
ok, cl = classes(big[:, 0], big[:, 1])
big, cl = big[ok], cl[ok]
table = {}
for (a, b), row in zip(big, cl):
    table.setdefault(row.tobytes(), (int(a), int(b)))
zero = np.zeros(cl.shape[1], np.uint8).tobytes()
table.setdefault(zero, ("inf", 1))
print(f"# H={H}: {len(big)} rational points, {len(table)} distinct classes, primes={len(PR)}")

base = rationals(BD, 1)
base = base[np.abs(base[:, 0]) <= BN * 1]
base = np.concatenate([rationals(BD, BN)])
base = base[np.abs(base[:, 0]) <= BN]
okb, clb = classes(base[:, 0], base[:, 1])
base, clb = base[okb], clb[okb]
# distinct base classes only
seen = {}
for (a, b), row in zip(base, clb):
    seen.setdefault(row.tobytes(), ((int(a), int(b)), row))
bl = list(seen.values())
print(f"# base points: {len(base)}, distinct base classes: {len(bl)}")

tested = hit = adm = 0
misses = []; hits = []
sgn_bytes = None
for i in range(len(bl)):
    for j in range(i + 1, len(bl)):
        (p1, r1), (p2, r2) = bl[i], bl[j]
        t = np.bitwise_xor(r1, r2)
        # admissibility: the first 4 bits are the real sign-pattern ratios; a single real s
        # has a monotone pattern, so test against the set of the 6 possible monotone patterns.
        bits = np.unpackbits(t)[:4]
        pat = [0] + list(bits)        # sign of u_i * u_1 ratio pattern
        changes = sum(pat[k] != pat[k + 1] for k in range(4))
        if changes > 1:
            continue
        adm += 1
        key = t.tobytes()
        if key in table:
            hit += 1; hits.append((p1, p2, table[key]))
        else:
            misses.append((p1, p2))
print(f"# admissible sum classes from distinct base pairs: {adm}; hit at height <= {H}: {hit}"
      f" ({100.0 * hit / max(adm, 1):.1f}%); missed: {len(misses)}")
print("# sample hits (s1, s2 -> s):")
for h in [h for h in hits if (2, 1) not in h[:2]] + hits[:3]:
    print("HIT", h)
print("# sample misses (s1, s2):")
for m in misses[:40]:
    print("MISS", m)
