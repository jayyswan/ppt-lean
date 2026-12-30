"""(M1) search for Wall-MOG3-Search.md: Mordell-Weil combinations on E' with square Z-coordinate.

E' : w_j^2 = Z + T_j (j=1,2,3) over Q(mu).  A slot is a point with Z a square (in Qbar(mu), i.e. c*square, c in Q).
Model: a = T1-T2, b = T1-T3, r = w1+w2, y = 2 r w3, y^2 = r^4 + (2a-4b) r^2 + a^2,
       Weierstrass  E : Y^2 = (x+A)(x^2-4a^2),  A = 2a-4b,  x = -2(y-r^2),  Y = 2r(2(y-r^2)-A).
Inverse: T=-x/2, r = -Y/(2(x+A)), y = r^2+T, w1 = (r+a/r)/2, Z = w1^2 - T1.

Families (all built from small random integer polynomials in mu, seeded):
  F1  one built-in slot s0:  T_j = w_j^2 - s0^2.                            test k*P, k=2..KMAX
  F2  two built-in slots s0,s1: w_j - v_j = r_j, w_j + v_j = (s0^2-s1^2)/r_j.  test aP+bQ, |a|,|b|<=CMAX
  F3  three built-in slots (4x3 array): Z_i = s_i^2 (i<=3), H=(h=0,w_i=s_i) on E_Z: h+s_i^2 = square,
      T_j = h(k_j H) - h(k_0 H)... we use T_j = h((j+1)H), j=1..3 (so {0,T1,T2,T3} = h(H..4H)).
      test aP1+bP2+cP3, |.|<=C3MAX.
Filter: a combination is a candidate if, at NSPEC specialisations mu0, its Z-values are nonzero and all pairwise
products are rational squares (necessary for Z = c*square in Q(mu)); built-in Z-classes are excluded by value.
Candidates are then confirmed symbolically (factor of num*den over Q, squarefree part constant).
Non-isotriviality of the forms: T2/T1 or T3/T1 nonconstant (checked symbolically).
Usage: python3 WALL_mog3_search.py [seed]
"""
import sys, random, time, itertools
import cypari2
pari = cypari2.Pari()
pari.allocatemem(2*10**9)
pari.default("parisizemax", 4*10**9)

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 20261230
random.seed(SEED)
SPECS = [pari(v) for v in ("3", "5", "7", "11", "13", "-2", "17/3")]
KMAX, CMAX, C3MAX = 12, 5, 3
m = pari('m')


def rpoly(deg, lo=-4, hi=4):
    while True:
        p = sum(random.randint(lo, hi) * m**i for i in range(deg + 1))
        if p != 0 and pari.poldegree(p, m) >= 1 if deg >= 1 else p != 0:
            return p


def is_sq_rat(q):
    return q != 0 and pari.issquare(q)


def square_class_const(zfun):
    """zfun in Q(m) nonzero: True iff zfun = c * square in Q(m)."""
    num, den = pari.numerator(zfun), pari.denominator(zfun)
    f = pari.factor(num * den)
    for e in f[1]:
        if int(e) % 2:
            return False
    return True


class Fam:
    def __init__(self, T, slots, label):
        self.T = T            # [T1,T2,T3] in Q(m)
        self.slots = slots    # list of (s, w1, w2, w3) in Q(m)
        self.label = label

    def ok_symbolic(self):
        T1, T2, T3 = self.T
        if any(t == 0 for t in self.T) or T1 == T2 or T1 == T3 or T2 == T3:
            return False
        # forms not constant up to Mobius  <=>  T2/T1 or T3/T1 nonconstant
        return pari.poldegree(pari.numerator(T2 / T1), m) + pari.poldegree(pari.denominator(T2 / T1), m) > 0 or \
            pari.poldegree(pari.numerator(T3 / T1), m) + pari.poldegree(pari.denominator(T3 / T1), m) > 0

    def check_slots(self):
        for (s, w1, w2, w3) in self.slots:
            for w, t in zip((w1, w2, w3), self.T):
                assert w**2 - s**2 - t == 0


def to_weier(a, b, s, w1, w2, w3, T1):
    r = w1 + w2
    y = 2 * r * w3
    A = 2 * a - 4 * b
    TT = y - r**2
    return [-2 * TT, 2 * r * (2 * TT - A)]


def Z_of(pt, a, b, T1):
    if len(pt) == 1:
        return None
    x, Y = pt
    A = 2 * a - 4 * b
    if x + A == 0:
        return None
    TT = -x / 2
    r = -Y / (2 * (x + A))
    if r == 0:
        return None
    w1 = (r + a / r) / 2
    return w1**2 - T1


def spec_data(fam, mu0):
    try:
        return _spec_data(fam, mu0)
    except cypari2.PariError:
        return None


def _spec_data(fam, mu0):
    T = [pari.subst(t, m, mu0) for t in fam.T]
    if any(t == 0 for t in T) or len(set(map(str, T))) < 3:
        return None
    T1, T2, T3 = T
    a, b = T1 - T2, T1 - T3
    A = 2 * a - 4 * b
    try:
        E = pari.ellinit([0, A, 0, -4 * a**2, -4 * a**2 * A])
        if E[11] == 0:   # discriminant
            return None
    except cypari2.PariError:
        return None
    pts = []
    for (s, w1, w2, w3) in fam.slots:
        vals = [pari.subst(v, m, mu0) for v in (s, w1, w2, w3)]
        if vals[1] + vals[2] == 0:
            return None
        P = to_weier(a, b, *vals, T1)
        assert pari.ellisoncurve(E, P)
        z = Z_of(P, a, b, T1)
        assert z is not None and z == vals[0]**2, (z, vals[0]**2)
        if z == 0:
            return None
        pts.append(P)
    return E, a, b, T1, pts


def run_family(fam, combos):
    """combos: list of coefficient tuples. Returns (#builtin classes, list of unforced candidate combos)."""
    data = []
    for mu0 in SPECS:
        d = spec_data(fam, mu0)
        if d is not None:
            data.append(d)
        if len(data) == 5:
            break
    if len(data) < 5:
        return None
    # infinite order of the built-in points (at one specialisation)
    E0, *_rest, pts0 = data[0]
    orders = [int(pari.ellorder(E0, P)) for P in pts0]
    builtin = []
    for idx in range(len(fam.slots)):
        builtin.append(tuple(str(d[4][idx] and Z_of(d[4][idx], d[1], d[2], d[3])) for d in data))
    builtin = set(builtin)
    classes = {}
    for c in combos:
        zs = []
        bad = False
        for (E, a, b, T1, pts) in data:
            P = [0]
            for ci, Pi in zip(c, pts):
                if ci:
                    P = pari.elladd(E, P, pari.ellmul(E, Pi, ci))
            z = Z_of(P, a, b, T1)
            if z is None or z == 0:
                bad = True
                break
            zs.append(z)
        if bad:
            continue
        key = tuple(map(str, zs))
        if key in classes:
            continue
        classes[key] = c
        if all(is_sq_rat(zs[0] * z) for z in zs[1:]):
            if key not in builtin:
                classes[key] = ('CAND', c)
    cands = [v[1] for v in classes.values() if isinstance(v, tuple) and v and v[0] == 'CAND']
    # control: every built-in slot class must be met by the combinations and pass the square test
    nsq = sum(1 for k in classes if k in builtin)
    assert nsq == len(builtin), (nsq, len(builtin))
    return orders, len(classes), cands


# --- symbolic Z of a combination, for confirming candidates -------------------------------
def symbolic_Z(fam, c):
    T1, T2, T3 = fam.T
    a, b = T1 - T2, T1 - T3
    A = 2 * a - 4 * b
    E = pari.ellinit([0, A, 0, -4 * a**2, -4 * a**2 * A])  # over Q(m)
    pts = [to_weier(a, b, *sl, T1) for sl in fam.slots]
    P = [0]
    for ci, Pi in zip(c, pts):
        if ci:
            P = pari.elladd(E, P, pari.ellmul(E, Pi, ci))
    return Z_of(P, a, b, T1)


# --- family generators ----------------------------------------------------------------------
def fam1(deg):
    s0 = rpoly(deg); w = [rpoly(deg) for _ in range(3)]
    return Fam([wj**2 - s0**2 for wj in w], [(s0, *w)], 'F1')


def fam2(deg):
    s0, s1 = rpoly(deg), rpoly(deg)
    D = s0**2 - s1**2
    ws, vs = [], []
    for _ in range(3):
        rj = rpoly(random.choice([0, 1]), -3, 3)
        if rj == 0:
            rj = pari(1)
        wj = (rj + D / rj) / 2
        vj = (D / rj - rj) / 2
        ws.append(wj); vs.append(vj)
    T = [wj**2 - s0**2 for wj in ws]
    return Fam(T, [(s0, *ws), (s1, *vs)], 'F2')


def fam3(deg):
    """4x3 array: B = {s1^2,s2^2,s3^2}, A = {h(H),h(2H),h(3H),h(4H)} on E_Z: h + s_i^2 square, H: h=0."""
    s = [rpoly(deg) for _ in range(3)]
    Zs = [si**2 for si in s]
    # E_Z is E' with shifts Zs; H = (h=0, w = s)
    T1, T2, T3 = Zs
    a, b = T1 - T2, T1 - T3
    if a == 0 or b == 0 or a == b:
        return None
    A = 2 * a - 4 * b
    EZ = pari.ellinit([0, A, 0, -4 * a**2, -4 * a**2 * A])
    H = to_weier(a, b, 0, s[0], s[1], s[2], T1)
    hs, ws = [], []
    for k in (2, 3, 4):
        P = pari.ellmul(EZ, H, k)
        x, Y = P
        r = -Y / (2 * (x + A)); TT = -x / 2; y = r**2 + TT
        w1 = (r + a / r) / 2; w2 = (r - a / r) / 2; w3 = y / (2 * r)
        h = w1**2 - T1
        hs.append(h); ws.append((w1, w2, w3))
    # forms T_j = h_j; slots s_i with witness w_i(k_j H)
    slots = []
    for i in range(3):
        slots.append((s[i], ws[0][i], ws[1][i], ws[2][i]))
    return Fam(hs, slots, 'F3')


def main():
    t0 = time.time()
    budget = float(sys.argv[2]) if len(sys.argv) > 2 else 1200.0
    plan = [('F1', 1, 3000), ('F1', 2, 1500), ('F1', 3, 500), ('F2', 1, 1500), ('F2', 2, 500),
            ('F3', 1, 400), ('F3', 2, 150)]
    # control: an isotrivial (constant) family; every Z is constant, so every class must be flagged
    ctrl = Fam([pari(16 - 9), pari(25 - 9), pari(49 - 9)], [(pari(3), pari(4), pari(5), pari(7))], 'ctrl')
    _o, ncl, cands = run_family(ctrl, [(k,) for k in range(1, KMAX + 1)])
    assert len(cands) == ncl - 1, (ncl, cands)
    print(f'control (constant forms 7,16,40; slot 3): all {ncl} Z-classes pass the filter, as they must')
    zc = pari('(m^2+1)^2*(m-3)^4/(m+5)^2*7')
    assert square_class_const(zc) and not square_class_const(zc * (m + 1))
    print('control: square_class_const accepts 7*square, rejects 7*square*(m+1)')
    combos1 = [(k,) for k in range(1, KMAX + 1)]
    combos2 = [(x, y) for x in range(-CMAX, CMAX + 1) for y in range(0, CMAX + 1) if (x, y) != (0, 0)]
    combos3 = [c for c in itertools.product(range(-C3MAX, C3MAX + 1), repeat=3) if c != (0, 0, 0)]
    tally = {}
    found = []
    for (lab, deg, count) in plan:
        done = 0; tested = 0; classes_total = 0
        while done < count and time.time() - t0 < budget:
            fam = {'F1': fam1, 'F2': fam2, 'F3': fam3}[lab](deg)
            done += 1
            if fam is None or not fam.ok_symbolic():
                continue
            fam.check_slots()
            combos = {'F1': combos1, 'F2': combos2, 'F3': combos3}[lab]
            res = run_family(fam, combos)
            if res is None:
                continue
            orders, ncl, cands = res
            if any(o != 0 for o in orders):
                continue
            tested += 1; classes_total += ncl
            for c in cands:
                z = symbolic_Z(fam, c)
                conf = z is not None and z != 0 and square_class_const(z)
                found.append((lab, deg, str(fam.T), str(fam.slots[0][0]), c, conf))
                print('CANDIDATE', lab, deg, c, 'confirmed' if conf else 'not confirmed', 'T =', fam.T, flush=True)
        tally[(lab, deg)] = (tested, classes_total)
        print(f'{lab} deg {deg}: families tested {tested}, distinct Z-classes tested {classes_total}, '
              f'elapsed {time.time()-t0:.0f}s', flush=True)
    print('SEED', SEED, 'KMAX', KMAX, 'CMAX', CMAX, 'C3MAX', C3MAX)
    print('confirmed unforced square Z:', sum(1 for f in found if f[5]))
    for f in found:
        print(f)


if __name__ == '__main__':
    main()
