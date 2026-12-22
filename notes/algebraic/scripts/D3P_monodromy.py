"""D3 section 5 partner condition, cuspidal-Bezier base: degree of the fixed-K-point system.

Curve: support function (slope coordinate t)
    H(t) = a/(t-z) + b/(t-z)^2 + l1*sqrt(Q1(t)) + l2*sqrt(Q2(t))      (a = 1 normalised)
point at slope s:  (H'(s), s H'(s) - H(s)).
Data: nine slopes s_i with chosen roots rho_ji = sqrt(Q_j(s_i)) (generic stand-in for the nine
conjugates of a K-point on D: rho_1^2 = Q1(s), rho_2^2 = Q2(s)).
Unknowns: b, l1, l2, z and a conic q (6 coefficients, one random linear normalisation).
Equations: q(P_i) = 0 for i = 1..9, alpha.q = 1.   10 equations, 10 unknowns.

N = number of isolated complex solutions for generic data, found by monodromy
(parameter loops in (s, Q1, Q2, rho) with rho free off the base point).
Floats are for discovery only.  Run: py -I D3P_monodromy.py [seed] [loops] [resume] [--force]
Progress goes to D3P_monodromy_seed<seed>.log (and stdout) as it runs; solutions are saved to
D3P_sols_seed<seed>.npy after every loop and every minute inside a loop, with the loop state in
D3P_state_seed<seed>.json.  Pass "resume" to continue a stopped run from its checkpoint.
A fresh run refuses to overwrite existing output files unless --force is given.
"""
import json, os, sys, time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from pptlib.outputs import guard_outputs, pop_force

pop_force()
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
NLOOPS = int(sys.argv[2]) if len(sys.argv) > 2 else 60
alpha = rng.normal(size=6) + 1j * rng.normal(size=6)


def crandn(*shape):
    return rng.normal(size=shape) + 1j * rng.normal(size=shape)


def pts_and_jac(x, s, Q1, Q2, r1, r2):
    b, l1, l2, z = x[:4]
    d = s - z
    w1x, w1y = Q1[0] * s + Q1[1], -Q1[1] * s - Q1[2]
    w2x, w2y = Q2[0] * s + Q2[1], -Q2[1] * s - Q2[2]
    X = 1 / d**2 + 2 * b / d**3 + l1 * w1x / r1 + l2 * w2x / r2
    Y = z / d**2 + b * (s + z) / d**3 + l1 * w1y / r1 + l2 * w2y / r2
    dX = np.array([2 / d**3, w1x / r1, w2x / r2, 2 / d**3 + 6 * b / d**4])
    dY = np.array([(s + z) / d**3, w1y / r1, w2y / r2,
                   1 / d**2 + 2 * z / d**3 + b * (1 / d**3 + 3 * (s + z) / d**4)])
    return X, Y, dX, dY


def F(x, p):
    s, Q1, Q2, r1, r2 = p
    q = x[4:]
    X, Y, dX, dY = pts_and_jac(x, s, Q1, Q2, r1, r2)
    mon = np.array([np.ones_like(X), X, Y, X**2, X * Y, Y**2])
    G = q @ mon
    qX = q[1] + 2 * q[3] * X + q[4] * Y
    qY = q[2] + q[4] * X + 2 * q[5] * Y
    J = np.zeros((10, 10), complex)
    J[:9, :4] = (qX * dX + qY * dY).T
    J[:9, 4:] = mon.T
    J[9, 4:] = alpha
    return np.append(G, alpha @ q - 1), J


def track_rho(s0, s1, Qa0, Qa1, Qb0, Qb1, r1, r2, n=400):
    """continue rho_j = sqrt(Q_j(s)) along the linear segment; returns end values."""
    for k in range(1, n + 1):
        u = k / n
        s = (1 - u) * s0 + u * s1
        A = (1 - u) * Qa0 + u * Qa1
        B = (1 - u) * Qb0 + u * Qb1
        v1 = np.sqrt(A[0] * s**2 + 2 * A[1] * s + A[2])
        v2 = np.sqrt(B[0] * s**2 + 2 * B[1] * s + B[2])
        r1 = np.where(np.abs(v1 - r1) < np.abs(v1 + r1), v1, -v1)
        r2 = np.where(np.abs(v2 - r2) < np.abs(v2 + r2), v2, -v2)
    return r1, r2


def param_at(seg, u):
    a0, a1 = seg
    return tuple((1 - u) * c0 + u * c1 for c0, c1 in zip(a0, a1))


def track(x, seg):
    """track solution x along the linear parameter segment seg (u: 0 -> 1).
    Parameters are (s, Q1, Q2, r1, r2) with r free: the relation r^2 = Q(s) holds only at the
    base point, so loops avoid square-root branch bookkeeping and still return exact solutions."""
    u, h = 0.0, 0.02
    while u < 1:
        h = min(h, 1 - u)
        un = u + h
        p_cur, p_new = param_at(seg, u), param_at(seg, un)
        G0, J0 = F(x, p_cur)
        G1, _ = F(x, p_new)
        try:
            dx = -np.linalg.solve(J0, G1 - G0)
        except np.linalg.LinAlgError:
            return None
        y = x + dx
        ok = False
        for it in range(6):
            G, J = F(y, p_new)
            try:
                st = np.linalg.solve(J, G)
            except np.linalg.LinAlgError:
                break
            y = y - st
            if np.linalg.norm(st) < 1e-10 * (1 + np.linalg.norm(y)):
                ok = it <= 3
                break
        if ok and np.linalg.norm(y - x) < 0.3 * (1 + np.linalg.norm(x)):
            x, u = y, un
            h = min(1.5 * h, 0.05)
        else:
            h /= 2
            if h < 1e-8:
                return None
        if np.linalg.norm(x) > 1e8:
            return None
    return x


def refine(x, p):
    for _ in range(8):
        G, J = F(x, p)
        x = x - np.linalg.solve(J, G)
    G, J = F(x, p)
    return x, np.linalg.norm(G), np.linalg.cond(J)


# ---- start system: random solution, then nine data slopes on the curve/conic ----
x0 = crandn(10)
x0[4:] /= alpha @ x0[4:]
Q1, Q2 = crandn(3), crandn(3)


def slope_system(v):
    s, r1, r2 = v
    X, Y, dX, dY = pts_and_jac(x0, np.array([s]), Q1, Q2, np.array([r1]), np.array([r2]))
    q = x0[4:]
    return np.array([q @ np.array([1, X[0], Y[0], X[0]**2, X[0] * Y[0], Y[0]**2]),
                     r1**2 - (Q1[0] * s**2 + 2 * Q1[1] * s + Q1[2]),
                     r2**2 - (Q2[0] * s**2 + 2 * Q2[1] * s + Q2[2])])


found = []
for trial in range(4000):
    v = crandn(3) * 2
    for it in range(60):
        f = slope_system(v)
        Jn = np.zeros((3, 3), complex)
        for k in range(3):
            e = np.zeros(3, complex); e[k] = 1e-7
            Jn[:, k] = (slope_system(v + e) - f) / 1e-7
        try:
            v = v - np.linalg.solve(Jn, f)
        except np.linalg.LinAlgError:
            break
    if np.linalg.norm(slope_system(v)) < 1e-11 and abs(v[0] - x0[3]) > 1e-3:
        if all(np.linalg.norm(v - w) > 1e-6 for w in found):
            found.append(v)
    if len(found) >= 9:
        break
assert len(found) >= 9, len(found)
S = np.array([w[0] for w in found[:9]])
R1 = np.array([w[1] for w in found[:9]])
R2 = np.array([w[2] for w in found[:9]])
p0 = (S, Q1, Q2, R1, R2)
x0, res, cnd = refine(x0, p0)
print(f"start: residual {res:.2e}, cond(J) {cnd:.2e}  (finite cond => isolated: count 5 vs 4 holds)")
START_RES, START_CND = res, cnd


# ---- monodromy loops, with logging and checkpoints ----
# D3P_degen.py and D3P_real.py import this module to rebuild the base point p0 for a seed;
# everything above runs on import, so keep it deterministic in the seed.
def main():
    global sols
    sols = [x0]

    SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    RESUME = len(sys.argv) > 3 and sys.argv[3] == "resume"
    SOLS_FILE = os.path.join(HERE, f"D3P_sols_seed{SEED}.npy")
    STATE_FILE = os.path.join(HERE, f"D3P_state_seed{SEED}.json")
    LOG_FILE = os.path.join(HERE, f"D3P_monodromy_seed{SEED}.log")
    if not RESUME:
        guard_outputs(SOLS_FILE, STATE_FILE, LOG_FILE)
    PROGRESS_EVERY = 60.0     # seconds between in-loop progress lines and checkpoints
    logf = open(LOG_FILE, "a" if RESUME else "w", encoding="utf-8")
    T0 = time.time()


    def log(msg):
        line = f"[{time.strftime('%H:%M:%S')} +{time.time() - T0:7.0f}s] {msg}"
        print(line, flush=True)
        logf.write(line + "\n")
        logf.flush()


    def checkpoint(loop_next, stable):
        """write solutions and loop state atomically (tmp file + rename), so a kill never corrupts them"""
        with open(SOLS_FILE + ".tmp", "wb") as fh:
            np.save(fh, np.array(sols))
        os.replace(SOLS_FILE + ".tmp", SOLS_FILE)
        with open(STATE_FILE + ".tmp", "w") as fh:
            json.dump({"seed": SEED, "n": len(sols), "loop_next": loop_next, "stable": stable}, fh)
        os.replace(STATE_FILE + ".tmp", STATE_FILE)


    def is_new(y):
        return all(np.linalg.norm(y - w) > 1e-6 * (1 + np.linalg.norm(w)) for w in sols)


    start_loop, stable = 0, 0
    if RESUME and os.path.exists(SOLS_FILE):
        loaded = np.load(SOLS_FILE)
        # the saved solutions live at this run's base point p0 (same seed); re-check that
        bad = 0
        sols = []
        for y in loaded:
            try:
                y, res, _ = refine(y, p0)
            except np.linalg.LinAlgError:
                res = np.inf
            if res < 1e-9 and is_new(y):
                sols.append(y)
            else:
                bad += 1
        if os.path.exists(STATE_FILE):
            st = json.load(open(STATE_FILE))
            start_loop, stable = st["loop_next"], st["stable"]
        log(f"resumed: {len(sols)} solutions from {SOLS_FILE} ({bad} rejected), from loop {start_loop}")
    else:
        log(f"seed {SEED}, {NLOOPS} loops max; start residual {START_RES:.2e}, cond {START_CND:.2e}")
    checkpoint(start_loop, stable)

    for loop in range(start_loop, NLOOPS):
        # per-loop generator: loops are reproducible and a resumed run picks up the same sequence
        lr = np.random.default_rng([SEED, 7919, loop])
        sc = 0.6
        P1 = tuple(c + sc * (lr.normal(size=c.shape) + 1j * lr.normal(size=c.shape)) for c in p0)
        P2 = tuple(c + sc * (lr.normal(size=c.shape) + 1j * lr.normal(size=c.shape)) for c in p0)
        legs = [(p0, P1), (P1, P2), (P2, p0)]
        batch = list(sols)
        new = fails = 0
        t_loop = t_last = time.time()
        for i, x in enumerate(batch):
            y = x
            for leg in legs:
                y = track(y, leg)
                if y is None:
                    break
            if y is None:
                fails += 1
            else:
                try:
                    y, res, _ = refine(y, p0)
                except np.linalg.LinAlgError:
                    res = np.inf
                if res < 1e-9 and is_new(y):
                    sols.append(y)
                    new += 1
                elif res >= 1e-9:
                    fails += 1
            now = time.time()
            if now - t_last > PROGRESS_EVERY:
                rate = (i + 1) / (now - t_loop)
                log(f"  loop {loop}: tracked {i + 1}/{len(batch)}, +{new} new, {fails} failed, "
                    f"total {len(sols)}, {rate:.2f} paths/s, ~{(len(batch) - i - 1) / rate:.0f}s left")
                checkpoint(loop, stable)      # mid-loop: keeps new solutions; loop restarts on resume
                t_last = now
        stable = 0 if new else stable + 1
        checkpoint(loop + 1, stable)
        log(f"loop {loop}: {len(sols)} solutions (+{new}, {fails} failed paths), stable {stable}, "
            f"{time.time() - t_loop:.0f}s")
        if stable >= 6:
            break
    log(f"N (monodromy lower bound) = {len(sols)}; saved {SOLS_FILE}")


if __name__ == "__main__":
    main()
