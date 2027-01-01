# Check of the ramification count in Wall-Helper-After-Field.md §3 (curve case m = n+1).
# The helpers U of degree m with prescribed values U(a_i)=eps_i form the pencil
#   U_t = L + (X+t) f,  f = prod (X-a_i),  L = Lagrange interpolant of eps.
# Claim used in §3: over the t-line the roots have monodromy only at the
# simple zeros of disc_X(U_t), which number exactly 2m-2, and none at t = oo.
# Then Riemann-Hurwitz gives 2g-2 = (m-4)[S_m:W] for the curve F/W, the same as
# the Hurwitz formula q^*K = (n-3) sum e_j of §3.
import random, sympy as sp
X, t = sp.symbols('X t')
random.seed(1)
def check(n):
    m = n + 1
    while True:
        a = random.sample(range(-20, 21), n)
        eps = [random.randint(-30, 30) or 1 for _ in range(n)]
        f = sp.prod([X - ai for ai in a])
        L = sp.interpolate(list(zip(a, eps)), X)
        U = sp.expand(L + (X + t) * f)
        D = sp.Poly(sp.discriminant(U, X), t)
        sqf = sp.gcd(D, D.diff(t)).degree() == 0
        # behaviour at t = oo: roots tend to the a_i and to -t; a_i distinct, so no collision
        print(f"n={n} m={m} a={a} eps={eps}: deg_t disc = {D.degree()} (expected {2*m-2}), squarefree = {sqf}")
        return D.degree() == 2*m - 2 and sqf
ok = all(check(n) for n in (3, 5, 7))
print("curve-case count confirmed" if ok else "MISMATCH")
