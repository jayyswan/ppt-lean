"""(M1, structured) Third form on the Theorem N2 family, for Wall-MOG3-Search.md.

Theorem N2 (Wall-Moving-Gonality §2.1): over Q(mu), lam = (mu^2+4mu+1)(3mu^2+4mu-1)/(4mu^2), slots s_k = s(kP), k>=1,
with s^2+1 and s^2+lam squares (P on E_a: Y^2=(x+a)(x-2)(x+2), a=4lam-2).  Add a third form X^2+T3 with T3 a point of
  E_B : h + s_i^2 = square (i=1,2,3),   B = {s_1^2, s_2^2, s_3^2},
which has the known points h = 0, 1, lam (with sign choices of the witnesses).  T3 = h(aH0 + bH1 + cHlam).
Then slots s_1, s_2, s_3 are honest for {1, lam, T3}; test whether any further s_k (4 <= k <= KMAX) is honest,
i.e. s_k^2 + T3 = c * square in Q(mu).  Filter by specialisation at 5 values of mu (necessary condition),
as in WALL_mog3_search.py.  A hit would be a 4x4 (or larger) array with Mordell-Weil structure.
Usage: python3 WALL_mog3_n2third.py
"""
import itertools, time
import cypari2
pari = cypari2.Pari()
pari.allocatemem(10**9)

KMAX = 12
SPECS = [pari(v) for v in ("2", "3", "5", "7/2", "11")]
CR = 4   # |a|,|b|,|c| <= CR


def n2_slots(mu0):
    lam = (mu0**2 + 4 * mu0 + 1) * (3 * mu0**2 + 4 * mu0 - 1) / (4 * mu0**2)
    a = 4 * lam - 2
    E = pari.ellinit([0, a, 0, -4, -4 * a])
    P = [-2 * mu0 * (mu0 + 4), -2 * (mu0**2 + 4 * mu0 - 1) * (mu0**2 + 4 * mu0 + 1) / mu0]
    assert pari.ellisoncurve(E, P) and pari.ellorder(E, P) == 0
    out = []
    for k in range(1, KMAX + 1):
        x, Y = pari.ellmul(E, P, k)
        u = -Y / (2 * (x + a))
        y = -x / 2 + u**2
        s = (u - 1 / u) / 2
        w1 = (u + 1 / u) / 2
        w2 = y / (2 * u)
        assert s**2 + 1 == w1**2 and s**2 + lam == w2**2
        out.append((s, w1, w2))
    return lam, out


def weier(shifts, ws):
    T1, T2, T3 = shifts
    a, b = T1 - T2, T1 - T3
    A = 2 * a - 4 * b
    E = pari.ellinit([0, A, 0, -4 * a**2, -4 * a**2 * A])
    return E, a, b, A


def to_pt(a, b, A, ws):
    w1, w2, w3 = ws
    r = w1 + w2
    y = 2 * r * w3
    TT = y - r**2
    return [-2 * TT, 2 * r * (2 * TT - A)]


def h_of(Pt, a, A, T1):
    if len(Pt) == 1:
        return None
    x, Y = Pt
    if x + A == 0:
        return None
    r = -Y / (2 * (x + A))
    if r == 0:
        return None
    w1 = (r + a / r) / 2
    return w1**2 - T1


def main():
    t0 = time.time()
    signs = [(1, 1, 1), (1, 1, -1), (1, -1, 1), (-1, 1, 1)]
    data = []
    for mu0 in SPECS:
        lam, sl = n2_slots(mu0)
        shifts = [sl[i][0]**2 for i in range(3)]
        E, a, b, A = weier(shifts, None)
        H0 = to_pt(a, b, A, [sl[i][0] for i in range(3)])
        H1 = {e: to_pt(a, b, A, [e[i] * sl[i][1] for i in range(3)]) for e in signs}
        Hl = {e: to_pt(a, b, A, [e[i] * sl[i][2] for i in range(3)]) for e in signs}
        for Pt, hv in [(H0, 0), (H1[signs[0]], 1), (Hl[signs[0]], lam)]:
            assert pari.ellisoncurve(E, Pt) and h_of(Pt, a, A, shifts[0]) == hv
        data.append((lam, sl, E, a, A, shifts[0], H0, H1, Hl))
    seen, tested, hits = set(), 0, []
    for e1, e2 in itertools.product(signs, signs):
        for c in itertools.product(range(-CR, CR + 1), repeat=3):
            if c == (0, 0, 0):
                continue
            hs = []
            ok = True
            for (lam, sl, E, a, A, T1, H0, H1, Hl) in data:
                Pt = pari.elladd(E, pari.elladd(E, pari.ellmul(E, H0, c[0]), pari.ellmul(E, H1[e1], c[1])),
                                 pari.ellmul(E, Hl[e2], c[2]))
                h = h_of(Pt, a, A, T1)
                if h is None or h == 0 or h == 1 or h == lam:
                    ok = False; break
                hs.append(h)
            if not ok:
                continue
            key = tuple(map(str, hs))
            if key in seen:
                continue
            seen.add(key)
            tested += 1
            # T3 = h must not make the forms Mobius-constant: T3 / 1 nonconstant (values differ across mu0)
            if len(set(key)) == 1:
                continue
            for k in range(3, KMAX):   # s_{k+1}, k+1 >= 4
                vals = [d[1][k][0]**2 + hv for d, hv in zip(data, hs)]
                if all(v != 0 for v in vals) and all(pari.issquare(vals[0] * v) for v in vals[1:]):
                    hits.append((e1, e2, c, k + 1))
                    print('CANDIDATE', e1, e2, c, 'slot k =', k + 1, flush=True)
    print(f'third forms T3 tested (distinct h-classes): {tested}; slots s_4..s_{KMAX} tested against each; '
          f'candidates passing the specialisation filter: {len(hits)}; {time.time()-t0:.0f}s')


if __name__ == '__main__':
    main()
