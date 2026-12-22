"""WALL_tschirnhaus_adjoint.py -- checks for notes/algebraic/Wall-Tschirnhaus-Adjoint.md  [exact]

Part 1. Degree bookkeeping on V = V_{D-4} = {e_1=...=e_{D-4}=0} in P^{D-1}:
        c_3 = (D-4)(D-3)/2 - D,  K_P(D-3,D-2,D-1,D) = O(-(4D-6)),
        ramification divisor of V -> V/S_D:  c_3 + (4D-6) = D(D-1)/2 = deg(Vandermonde).
        Table of the Theorem D bound c_3 + D - 1 against D and c_3 + 1.
Part 2. S_D-invariant tangent fields of V (Remark 4.1): h in A = R[X]/(F),
        F = X^D + aX^3 + bX^2 + cX + d, with h*F' in R<1,X,X^2,X^3> mod F.
        Prints the weights where the solution space exceeds the Euler multiples.
        Expected: first new weight (D-3)(D-4) for D = 8, 9 (and 10 with --big).
Part 3. Lemma A (Jac in adj): on the standard blow-up charts, the coefficient of d/dz in
        the lift of every d/dx_i is divisible by z^{1-k} and the other coefficients by z^{-k}.
Part 4. Lower bound h^0(T_V(a)) >= D h(a+1) - h(a) - sum_{k=1}^{D-4} h(a+k) (Hilbert function h of V):
        first a where it is positive, against c_3 (Remark 4.1; a lower bound only).
Run: python3 WALL_tschirnhaus_adjoint.py [--big]     (sympy; Part 2 at D=10 takes minutes)
"""
import sys
import sympy as sp

def part1():
    print("Part 1: D, c3, c3+4D-6, D(D-1)/2, bound c3+D-1, need > D-1 and > c3+1")
    ok = True
    for D in range(8, 41):
        c3 = (D - 4) * (D - 3) // 2 - D
        r = c3 + 4 * D - 6
        ok &= (r == D * (D - 1) // 2)
        if D <= 16 or D % 10 == 0:
            b = c3 + D - 1
            print(D, c3, r, D * (D - 1) // 2, b, b > D - 1, b > c3 + 1)
    Ds = sp.symbols('D')
    ident = sp.expand((Ds - 4) * (Ds - 3) / 2 - Ds + 4 * Ds - 6 - Ds * (Ds - 1) / 2)
    print("symbolic identity residue:", ident, "| numeric all ok:", ok)
    print("c3 >= 1 (so c3+D-1 > D-1) first at D =", min(D for D in range(5, 50) if (D-4)*(D-3)//2 - D >= 1))

def monos(w, wts):
    out = []
    def rec(i, rem, cur):
        if i == 4:
            if rem == 0:
                out.append(tuple(cur))
            return
        for e in range(rem // wts[i] + 1):
            rec(i + 1, rem - e * wts[i], cur + [e])
    if w < 0:
        return []
    rec(0, w, [])
    return out

def part2(D, wmax):
    a, b, c, d, X = sp.symbols('a b c d X')
    wts = [D - 3, D - 2, D - 1, D]
    F = X**D + a*X**3 + b*X**2 + c*X + d
    Fp = sp.diff(F, X)
    red = {k: sp.rem(X**k, F, X) for k in range(2 * D)}
    found = []
    for w in range(0, wmax + 1):
        unknowns = [(j, m) for j in range(D) for m in monos(w - j, wts)]
        if not unknowns:
            continue
        syms = sp.symbols('u0:%d' % len(unknowns))
        h = sum(s * X**j * a**m[0] * b**m[1] * c**m[2] * d**m[3] for s, (j, m) in zip(syms, unknowns))
        prod = sp.Poly(sp.expand(h * Fp), X)
        tot = sp.Poly(sp.expand(sum(co * red[k] for (k,), co in prod.terms())), X)
        eqs = []
        for (k,), co in tot.terms():
            if k >= 4:
                eqs += sp.Poly(co, a, b, c, d).coeffs()
        dim = len(syms) - (sp.Matrix([[sp.diff(e, s) for s in syms] for e in eqs]).rank() if eqs else 0)
        euler = len(monos(w - 1, wts))
        if dim != euler:
            found.append((w, dim, euler))
    first = found[0][0] if found else None
    print("Part 2: D=%d, first weight with non-Euler invariant tangent field: %s ; (D-3)(D-4) = %d"
          % (D, first, (D - 3) * (D - 4)))
    return first

def part3():
    z, w1, w2, t = sp.symbols('z w1 w2 t')
    charts = {
        "point in C^2 (k=1)": ([z, z*w1], [z, w1], 1),
        "point in C^3 (k=2)": ([z, z*w1, z*w2], [z, w1, w2], 2),
        "line in C^3 (k=1)": ([z, z*w1, t], [z, w1, t], 1),
        "two point blow-ups in C^2, chart (z, z^2 w) (k=2)": ([z, z**2*w1], [z, w1], 2),
    }
    for name, (xs, ys, k) in charts.items():
        J = sp.Matrix([[sp.diff(x, y) for y in ys] for x in xs])
        det = sp.factor(J.det())
        Jinv = sp.simplify(J.inv())  # rows: d/dy_l components of d/dx_i
        ok = True
        for i in range(len(xs)):
            for l in range(len(ys)):
                coeff = sp.simplify(Jinv[l, i])
                need = (1 - k) if l == 0 else -k
                val = sp.simplify(coeff * z**(-need))
                num, den = sp.fraction(sp.together(val))
                if sp.Poly(den, z).eval(0) == 0:
                    ok = False
        print("Part 3:", name, "det =", det, "| lift in z^{-k}<z d/dz, d/dw>:", ok)

def part4():
    def HF(D, N):
        s = [0] * (N + 1); s[0] = 1
        for k in range(1, D - 3):
            for i in range(N, k - 1, -1):
                s[i] -= s[i - k]
        for _ in range(D):
            for i in range(1, N + 1):
                s[i] += s[i - 1]
        return s
    print("Part 4: D, c3, first a with positive lower bound, a/D^2")
    for D in list(range(8, 21)) + [30, 50, 100]:
        h = HF(D, D * D + D)
        c3 = (D - 4) * (D - 3) // 2 - D
        a0 = next(a for a in range(D * D) if D * h[a + 1] - h[a] - sum(h[a + k] for k in range(1, D - 3)) > 0)
        print(D, c3, a0, round(a0 / D**2, 3), "a0 > c3:", a0 > c3)

if __name__ == "__main__":
    part1()
    part2(8, 22)
    part2(9, 32)
    if "--big" in sys.argv:
        part2(10, 44)
    part3()
    part4()
