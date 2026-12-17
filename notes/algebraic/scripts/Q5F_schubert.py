"""Plucker degree and numerical invariants of F = F_1(X_d) for a hypersurface X_d in P^n,
assuming dim F = 2n-3-d (so F is the zero scheme of a regular section of Sym^d S^* on G(2,n+1)).

int_{G(2,N)} f(x,y) = (1/2) * coeff_{x^{N-1} y^{N-1}} [ f(x,y) * (-(x-y)^2) ]   (x, y Chern roots of S^*)
Normalisation checked on lines on the quintic threefold (2875) and cubic surface (27).
"""
import sympy as sp
x, y = sp.symbols("x y")

def integrate(f, N):
    g = sp.Poly(sp.expand(f * (-(x - y) ** 2)), x, y)
    return sp.Rational(g.coeff_monomial(x ** (N - 1) * y ** (N - 1)), 2) * (-1) ** 0

def ctop_sym(d):
    return sp.prod([a * x + (d - a) * y for a in range(d + 1)])

def degF(n, d):
    N = n + 1
    dimF = 2 * n - 3 - d
    return integrate(ctop_sym(d) * (x + y) ** dimF, N)

assert degF(3, 3) == 27, degF(3, 3)
assert degF(4, 5) == 2875, degF(4, 5)
print("controls ok: 27 lines on cubic surface, 2875 on quintic threefold")
n, d = 7, 5
print(f"F_1(quintic in P^7): dim {2*n-3-d}, Plucker degree {degF(n, d)}")
# canonical class: omega_F = O(d(d+1)/2 - n - 1)
print("omega_F = O(%d)" % (d * (d + 1) // 2 - n - 1))
# K_F^6 = 7^6 * deg
print("K_F^6 =", 7 ** 6 * degF(n, d))
# for comparison: lines on a quintic through a general point of P^7? (dim of lines through a point = n-1-d = 1)
