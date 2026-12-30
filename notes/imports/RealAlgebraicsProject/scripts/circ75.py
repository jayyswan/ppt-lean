# circ75.py -- session 75: torus normal form of the y-quadratic rows (S75.1).
# For a partner curve that is quadratic in y over the x-line (egg, ellipse, hyperbola) crossed with
# the P-affine image of a fixed graph y = S(x) of degree d (T = S + P-linear), the crossing polynomial
# is chi = T^2 + q.  Cayley parameter t of each crossing u, s = t/sqrt(c'), and
#   elliptic (egg, ellipse; q has positive leading coefficient on [nu1, nu2]):  zeta = (s + i)/(s - i)
#   hyperbolic (hyperbola; q = -c'(x - nu1)(x - nu2)):                        xi   = (s - 1)/(s + 1)
# Claims checked here (planted data, mpmath at 40 digits):
#   (a) N zeta = 1 and Tr zeta^k = Tr zeta^-k for k = 1 .. m, with m = d - 3 (egg), d - 2 (ellipse),
#       and the first k = m + 1 fails generically;  hyperbola: N xi = 1, Tr xi^k = Tr xi^-k, k <= d - 2;
#   (b) the crossings u are an affine image of c = (zeta + 1/zeta)/2 (resp. C = (xi + 1/xi)/2);
#   (c) hence the shape of the top square root T_u is the shape of T_c: for T = x^5 - L x^3 + a x + b
#       the centred third power sum of c vanishes (C3(c) = 0), and for a general quintic T the
#       invariant -9 p2^3 / (16 p3^2) of centred c equals c3^3/c2^2 of the depressed T;
#   (d) self-inversive form: chi_zeta = prod (X - zeta_j) has e_{n-k} = conj(e_k) * e_n, e_n = 1, and
#       e_1, ..., e_m real (complex conjugation acts on the coefficients, which lie in C here).
# Usage: python3 circ75.py <seed> [trials]
import sys
import mpmath as mp
mp.mp.dps = 40

def polymul(a, b):
    r = [mp.mpf(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r

def polyadd(a, b):
    n = max(len(a), len(b)); a = [0] * (n - len(a)) + list(a); b = [0] * (n - len(b)) + list(b)
    return [x + y for x, y in zip(a, b)]

def peval(c, x):
    r = 0
    for co in c:
        r = r * x + co
    return r

def lin(r):
    return [mp.mpf(1), -r]

def tr(z, k):
    return mp.fsum([w**k for w in z])

def centred_ps(c, k):
    m = mp.fsum(c) / len(c)
    return mp.fsum([(w - m)**k for w in c])

def affine_fit(u, c):
    # least squares u = A + B c; return relative residual
    n = len(u); sc = mp.fsum(c); su = mp.fsum(u)
    scc = mp.fsum([w * w for w in c]); scu = mp.fsum([w * v for w, v in zip(c, u)])
    B = (n * scu - sc * su) / (n * scc - sc * sc); A = (su - B * sc) / n
    res = max(abs(v - A - B * w) for v, w in zip(u, c))
    return res / max(abs(v) for v in u), A, B

def depressed_inv(T):
    # T monic quintic coefficients [1, t4, t3, t2, t1, t0]; translate to kill t4, return c3^3/c2^2
    x = mp.mpf(0)
    sh = -T[1] / 5
    # expand T(y + sh) via Taylor
    coeffs = []
    poly = T[:]
    for k in range(6):
        val = peval(poly, sh)
        coeffs.append(val / mp.factorial(k))
        # derivative
        deg = len(poly) - 1
        poly = [poly[i] * (deg - i) for i in range(deg)]
    # coeffs[k] = coefficient of y^k
    c3, c2 = coeffs[3], coeffs[2]
    return c3**3 / c2**2

def run(seed, trials):
    import random
    rng = random.Random(seed)
    U = lambda a, b: mp.mpf(rng.uniform(a, b))
    worst = {}
    def note(key, val):
        worst[key] = max(worst.get(key, mp.mpf(0)), val)
    for row in ('egg', 'ellipse', 'hyperbola'):
        for d in (4, 5, 6):
            for trial in range(trials):
                # T: monic of degree d; for d = 5 alternate the x^5 - L x^3 shape and a general quintic
                if d == 5 and trial % 2 == 0:
                    L = U(-3, 3); T = [mp.mpf(1), 0, -L, 0, U(-1, 1), U(-1, 1)]; special = True
                else:
                    T = [mp.mpf(1)] + [U(-1.5, 1.5) for _ in range(d)]; special = False
                nu1, nu2 = sorted([U(-2, 2), U(-2, 2)]); cp = mp.e**U(-2, 2)
                if row == 'egg':
                    rho = nu2 + U(0.2, 2) if rng.random() < 0.5 else nu1 - U(0.2, 2)
                    q = polymul(polymul(lin(rho), lin(rho)), polymul(lin(nu1), lin(nu2)))
                    q = [cp * x for x in q]
                elif row == 'ellipse':
                    q = [cp * x for x in polymul(lin(nu1), lin(nu2))]
                else:
                    q = [-cp * x for x in polymul(lin(nu1), lin(nu2))]
                chi = polyadd(polymul(T, T), q)
                u = mp.polyroots(chi, maxsteps=400, extraprec=200)
                if row == 'egg':
                    t = [peval(T, w) / ((w - rho) * (w - nu1)) for w in u]
                else:
                    t = [peval(T, w) / (w - nu1) for w in u]
                g = mp.sqrt(cp); s = [w / g for w in t]
                n = len(u)
                if row == 'hyperbola':
                    z = [(w - 1) / (w + 1) for w in s]
                    m = d - 2
                else:
                    z = [(w + 1j) / (w - 1j) for w in s]
                    m = d - 3 if row == 'egg' else d - 2
                key = f'{row} d={d}'
                note(key + ' |N - 1|', abs(mp.fprod(z) - 1))
                for k in range(1, m + 1):
                    note(key + f' |Tr z^{k} - Tr z^-{k}|', abs(tr(z, k) - tr(z, -k)) / max(abs(w)**k + abs(w)**(-k) for w in z))
                # first failing order (should be O(1))
                fail = abs(tr(z, m + 1) - tr(z, -(m + 1))) / max(abs(w)**(m + 1) + abs(w)**(-(m + 1)) for w in z)
                worst[key + f' min |Tr z^{m+1} - Tr z^-{m+1}| (should be O(1))'] = min(worst.get(key + f' min |Tr z^{m+1} - Tr z^-{m+1}| (should be O(1))', mp.inf), fail)
                c = [(w + 1 / w) / 2 for w in z]
                res, A, B = affine_fit(u, c)
                note(key + ' affine residual u ~ A + B c', res)
                if d == 5:
                    if special:
                        note(key + ' |C3(c)| / Tr|c-mean|^3 (x^5 - L x^3 shape)', abs(centred_ps(c, 3)) / mp.fsum([abs(w - mp.fsum(c) / n)**3 for w in c]))
                    else:
                        p2, p3 = centred_ps(c, 2), centred_ps(c, 3)
                        inv_c = -9 * p2**3 / (16 * p3**2)
                        inv_T = depressed_inv(T)
                        note(key + ' rel. diff of shape invariants (general quintic)', abs(inv_c - inv_T) / abs(inv_T))
                # self-inversive charpoly with e_1..e_m real (elliptic rows only)
                if row != 'hyperbola':
                    # elementary symmetric by repeated multiplication
                    E = [mp.mpc(1)]
                    for w in z:
                        E = [ (E[i] if i < len(E) else 0) - (w * E[i - 1] if i >= 1 else 0) for i in range(len(E) + 1)]
                    e = [(-1)**k * E[k] for k in range(n + 1)]  # e[k] = e_k(z)
                    sc = max(abs(x) for x in e)
                    note(key + ' self-inversive |e_{n-k} - conj(e_k)|', max(abs(e[n - k] - mp.conj(e[k])) for k in range(n + 1)) / sc)
                    note(key + f' max |Im e_k|, k <= {m}', max(abs(mp.im(e[k])) for k in range(1, m + 1)) / sc)
    for k in sorted(worst):
        print(f'{k}: {mp.nstr(worst[k], 3)}')

if __name__ == '__main__':
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    trials = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    run(seed, trials)
