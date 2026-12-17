# Exact check: a trinomial step is a real fibre of the genus-0 Belyi polynomial w(w-1)^(n-1).
# Claim: for x^n + a x + b with root beta, a*b != 0, put w = -beta^(n-1)/a. Then
#   (i)  -w(w-1)^(n-1) = b^(n-1)/a^n =: u,
#   (ii) beta = b/(a(w-1)),  so  F(beta) = F(w)  (no radical needed),
#   (iii) d/dw [w(w-1)^(n-1)] = (w-1)^(n-2)(n w - 1): critical values 0, c_n = (1/n)((1-n)/n)^(n-1), and oo.
# Passport: [n] over oo, [1, n-1] over 0, [2, 1^(n-2)] over c_n (genus 0).
import sympy as sp
a, b, beta, w = sp.symbols('a b beta w')
for n in range(3, 13):
    bsub = -(beta**n + a*beta)               # beta is a root
    W = -beta**(n-1)/a
    lhs = sp.simplify(-W*(W-1)**(n-1) - bsub**(n-1)/a**n)
    rec = sp.simplify(bsub/(a*(W-1)) - beta)
    der = sp.factor(sp.diff(w*(w-1)**(n-1), w))
    assert lhs == 0 and rec == 0, n
    assert sp.expand(der - (w-1)**(n-2)*(n*w-1)) == 0, n
print("identities hold for n = 3..12")
