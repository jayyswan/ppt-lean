#!/usr/bin/env python3
"""Exact dimension of H^0(K) on (a resolution of) X_{n,m}/G, G = N_h x| S_k or S_k or trivial.

Wall-Canonical-Forms.md.  X_{n,m}: w_ij^2 = Y_i + z_j, cone coordinate ring = (+)_S w^S Sym(V^*),
V = {(Y,z): z_1 = 0}.  A canonical form is omega * P, deg P = d = (n-2)(m-2)-2, P = sum_S w^S Q_S.
Along the exceptional divisor over the flat L_{A,B}:  ord(w^S Q) = |S cap AxB| + 2 mult_{L_{A,B}} Q,
and ord(P) = min over S (characters differ).  Requirement (Joint Variety (2.1), B^proj):
req = (a-2)(b-2)-1, or (a-2)(b-2) on X/N_h when A = all rows and B avoids or contains all rational columns.
G-invariance of omega*P: helper column sign -> (-1)^n, helper transposition -> -1 (computed in the note).
Linear algebra mod a large prime (rank mod p <= rank over Q, so dims are upper bounds; equal for generic p).
Usage: python3 WALL_canonical_forms.py
"""
import itertools, sys, time
from math import comb
P = 2**31 - 1

def monomials(nv, deg):
    if nv == 0:
        if deg == 0: yield ()
        return
    for e in range(deg, -1, -1):
        for rest in monomials(nv - 1, deg - e):
            yield (e,) + rest

def poly_mul(a, b):
    r = {}
    for ma, ca in a.items():
        for mb, cb in b.items():
            m = tuple(x + y for x, y in zip(ma, mb))
            r[m] = (r.get(m, 0) + ca * cb) % P
    return r

def poly_pow(a, e, nv):
    r = {tuple([0]*nv): 1}
    for _ in range(e): r = poly_mul(r, a)
    return r

def rank_mod(rows, ncols):
    # rows: list of dict col->val ; gaussian elimination mod P
    piv = {}
    rk = 0
    for r in rows:
        r = dict(r)
        while r:
            c = min(r)
            if c in piv:
                pr = piv[c]; f = r[c]
                for cc, vv in pr.items():
                    r[cc] = (r.get(cc, 0) - f * vv) % P
                    if r[cc] == 0: del r[cc]
            else:
                inv = pow(r[c], P - 2, P)
                r = {cc: vv * inv % P for cc, vv in r.items()}
                piv[c] = r; rk += 1
                break
    return rk

class Setup:
    def __init__(self, n, r0, k, proj, quotient):
        self.n, self.r0, self.k, self.m = n, r0, k, r0 + k
        self.proj, self.quot = proj, quotient
        m = self.m
        self.d = (n - 2) * (m - 2) - 2
        # variables: Y_0..Y_{n-1}, z_1..z_{m-1} (z_0 = 0; column 0 rational, needs r0>=1)
        assert r0 >= 1
        self.nv = n + m - 1
        self.cache = {}
        self.flats = []
        rat = set(range(r0))
        for a in range(1, n + 1):
            for A in itertools.combinations(range(n), a):
                for b in range(1, m + 1):
                    for B in itertools.combinations(range(m), b):
                        if (a, b) == (1, 1) or (a, b) == (n, m): continue
                        req = (a - 2) * (b - 2) - 1
                        if proj and a == n:
                            Bs = set(B)
                            if not (Bs & rat) or rat <= Bs: req = (a - 2) * (b - 2)
                        if req > 0: self.flats.append((A, B, req))

    def quick_ok(self, S, deg):
        for A, B, req in self.flats:
            inter = sum(1 for (i, j) in S if i in A and j in B)
            if -(-(req - inter) // 2) > deg: return False
        return True

    def zvar(self, j): return None if j == 0 else self.n + j - 1

    def transform(self, A, B, deg):
        """For flat (A,B): substitution to coordinates where the flat is {u=0}; returns
        dict mono -> (ucount-graded image dict).  u-variables: Y_i (i in A minus a0) and z_j (j in B, j>0),
        plus Y_a0 itself if 0 in B."""
        key = (A, B, deg)
        if key in self.cache: return self.cache[key]
        nv = self.nv
        a0 = A[0]
        subs = {}
        uvars = set()
        if 0 in B:
            for i in A: uvars.add(i)
            for j in B:
                if j: uvars.add(self.zvar(j))
            for v in range(nv): subs[v] = {tuple(1 if t == v else 0 for t in range(nv)): 1}
        else:
            # Y_i = u_i + Y_a0 (i in A, i != a0);  z_j = u_j - Y_a0 (j in B)
            for v in range(nv): subs[v] = {tuple(1 if t == v else 0 for t in range(nv)): 1}
            ya0 = tuple(1 if t == a0 else 0 for t in range(nv))
            for i in A:
                if i == a0: continue
                e = tuple(1 if t == i else 0 for t in range(nv))
                subs[i] = {e: 1, ya0: 1}; uvars.add(i)
            for j in B:
                v = self.zvar(j)
                e = tuple(1 if t == v else 0 for t in range(nv))
                subs[v] = {e: 1, ya0: P - 1}; uvars.add(v)
        mons = list(monomials(nv, deg))
        idx = {mm: t for t, mm in enumerate(mons)}
        powcache = {}
        res = []
        for mm in mons:
            pol = {tuple([0]*nv): 1}
            for v, e in enumerate(mm):
                if e:
                    if (v, e) not in powcache: powcache[(v, e)] = poly_pow(subs[v], e, nv)
                    pol = poly_mul(pol, powcache[(v, e)])
            res.append(pol)
        uv = sorted(uvars)
        self.cache[key] = (mons, idx, res, uv)
        return self.cache[key]

    def HS_conditions(self, S, deg):
        """Rows (conditions) on coefficients of Q in Sym^deg for the character S."""
        rows = {}
        for A, B, req in self.flats:
            inter = sum(1 for (i, j) in S if i in A and j in B)
            mu = -(-(req - inter) // 2)
            if mu <= 0: continue
            if mu > deg: return None  # forces Q = 0
            mons, idx, res, uv = self.transform(A, B, deg)
            for t, pol in enumerate(res):
                for mm, c in pol.items():
                    if sum(mm[v] for v in uv) < mu:
                        key = (A, B, mm)
                        rows.setdefault(key, {})[t] = c
        return list(rows.values())

    def act_perm(self, perm_h, mons, idx):
        """Permutation of helper columns acting on Sym^deg (monomial permutation)."""
        n, r0 = self.n, self.r0
        vmap = list(range(self.nv))
        for h, h2 in enumerate(perm_h):
            vmap[self.zvar(r0 + h)] = self.zvar(r0 + h2)
        out = []
        for mm in mons:
            new = [0] * self.nv
            for v, e in enumerate(mm): new[vmap[v]] += e
            out.append(idx[tuple(new)])
        return out

def sign(perm):
    s, seen = 1, set()
    for i in range(len(perm)):
        if i in seen: continue
        j, L = i, 0
        while j not in seen: seen.add(j); j = perm[j]; L += 1
        if L % 2 == 0: s = -s
    return s

def h0K(n, r0, k, proj=True, quotient=True, verbose=False):
    st = Setup(n, r0, k, proj, quotient)
    d, m = st.d, st.m
    cells = [(i, j) for i in range(n) for j in range(m)]
    total = 0
    detail = []
    helpers = list(range(r0, m))
    # canonical orbit representatives under S_n x S_r0 x S_k (problem symmetry), with orbit sizes
    seen = set()
    perms_rows = list(itertools.permutations(range(n)))
    perms_rat = list(itertools.permutations(range(r0)))
    perms_hel = list(itertools.permutations(range(k)))
    def canon(S):
        best = None
        for pr in perms_rows:
            for pa in perms_rat:
                for ph in perms_hel:
                    T = tuple(sorted((pr[i], pa[j] if j < r0 else r0 + ph[j - r0]) for i, j in S))
                    if best is None or T < best: best = T
        return best
    for s in range(d % 2, d + 1, 2):
        deg = (d - s) // 2
        for S in itertools.combinations(cells, s):
            # quick prunes: row and column caps from point flats are implied by mu>deg check
            if proj and quotient:
                if any((sum(1 for (i, j) in S if j == h) - n) % 2 for h in helpers): continue
            if not st.quick_ok(S, deg): continue
            c = canon(S)
            if c in seen: continue
            seen.add(c)
            rows = st.HS_conditions(c, deg)
            if rows is None: continue
            mons = list(monomials(st.nv, deg)); idx = {mm: t for t, mm in enumerate(mons)}
            N = len(mons)
            rk = rank_mod(rows, N)
            dimH = N - rk
            if dimH == 0: continue
            # orbit of c under full symmetry W, and count G-invariants
            orbit = set()
            for pr in perms_rows:
                for pa in perms_rat:
                    for ph in perms_hel:
                        orbit.add(tuple(sorted((pr[i], pa[j] if j < r0 else r0 + ph[j - r0]) for i, j in c)))
            if quotient:
                Sset = set(c)
                stab = [ph for ph in perms_hel
                        if set((i, j if j < r0 else r0 + ph[j - r0]) for i, j in c) == Sset]
                # invariants: Q o pi = sgn(pi) Q  for pi in stab  (column signs handled by parity)
                # dimension of invariant subspace of H_S = rank of Reynolds on H_S:
                # compute dim{Q in H_S : Q - sgn(pi) Q o pi = 0}
                extra = []
                for ph in stab:
                    if all(ph[t] == t for t in range(k)): continue
                    mp = st.act_perm(ph, mons, idx)
                    sg = sign(ph)
                    for t in range(N):
                        row = {t: 1}
                        tt = mp[t]
                        row[tt] = (row.get(tt, 0) - sg) % P
                        if row[tt] == 0: del row[tt]
                        if row: extra.append(row)
                # Q o pi as function: coefficient map; condition coefficients: c_t = sg * c_{pi(t)}
                rk2 = rank_mod(rows + extra, N)
                inv = N - rk2
                # number of G-orbits in the W-orbit: G-orbits of helper perms
                gorb = len(set(tuple(sorted((i, j if j < r0 else r0 + ph[j - r0]) for i, j in c)) for ph in perms_hel))
                n_g_orbits = len(orbit) // gorb
                contrib = inv * n_g_orbits
            else:
                contrib = dimH * len(orbit)
            if contrib:
                detail.append((s, c, dimH, contrib))
                total += contrib
    return total, detail

if __name__ == "__main__":
    tests = [
        ("control X_{6,3} honest, no quotient (expect 2)", (6, 3, 0, False, False)),
        ("control X_{8,3} honest (expect 3)", (8, 3, 0, False, False)),
        ("X_{4,4} honest r0=4 (general type, d=2)", (4, 4, 0, False, False)),
        ("X_{5,4} honest r0=4", (5, 4, 0, False, False)),
        ("proj r0=3 k=1, n=5 (B^proj general type)", (5, 3, 1, True, True)),
        ("proj r0=3 k=2, n=5 (window, LP fails)", (5, 3, 2, True, True)),
        ("proj r0=2 k=2, n=5 (RU type)", (5, 2, 2, True, True)),
        ("proj r0=3 k=2, n=6 (window, LP fails)", (6, 3, 2, True, True)),
    ]
    sel = sys.argv[1:] 
    for name, args in tests:
        if sel and not any(s in name for s in sel): continue
        t0 = time.time()
        tot, det = h0K(*args)
        print(f"{name}: h^0(K) = {tot}   [{time.time()-t0:.1f}s]")
        for s, c, dimH, contrib in det[:12]:
            print(f"    |S|={s} S={c} dimH_S={dimH} contributes {contrib}")
        sys.stdout.flush()
