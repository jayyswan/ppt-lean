\\ gen101.gp (session 101): generic Galois groups of the crossing rows, by one rational specialisation each.
\\ Completes the hypothesis of S100.3 (gen100.gp covered the unbounded engines).
\\ Degree <= 11: polgalois (pari-galdata). Degree >= 12: Dedekind test with Frobenius cycle types mod p:
\\ an n-cycle, an (n-1)+1 pattern (=> 2-transitive) and a pattern 2 + odd parts (=> a transposition) give S_n.
\\ Run: gp -q gen101.gp
default(parisize, 4*10^8);
grp(f) = if(!polisirreducible(f), Str("reducible ", factor(f)[,1]~), my(g = polgalois(f)); Str(g[4], " order ", g[1]));
pat(f, p) = my(F = factormod(f, p)[,1]); vecsort(vector(#F, i, poldegree(F[i])));
\\ Dedekind S_n test; returns [has n-cycle, has (n-1)+1, has transposition power, primes used]
snTest(f, B = 3000) = {
  f = f / content(f); my(n = poldegree(f), d = poldisc(f) * pollead(f), a = 0, b = 0, c = 0, used = []);
  if(!polisirreducible(f), return("reducible"));
  forprime(p = 3, B, if(d % p == 0, next);
    my(v = pat(f, p));
    if(!a && #v == 1, a = p; used = concat(used, p));
    if(!b && #v == 2 && v[1] == 1 && v[2] == n - 1, b = p; used = concat(used, p));
    if(!c && #select(x -> x == 2, v) == 1 && #select(x -> x % 2 == 0, v) == 1, c = p; used = concat(used, p));
    if(a && b && c, break));
  if(a && b && c, Str("S_", n, " (Dedekind; primes ", used, ")"), Str("inconclusive ", [a, b, c]));
}
G(f) = if(poldegree(f) <= 11, grp(f), snTest(f));
rr(f) = polsturm(f);
\\ random-looking rational dials
U = t^3 - 2/3*t^2 + 5/7*t - 1/2; V = t^3 + 1/3*t^2 - 4/5*t + 2/9;
\\ fact 5: U^3 + lambda U^2 + V^2
f5 = subst(U^3 + 3/11*U^2 + V^2, t, x);
print("fact 5 U^3 + (3/11)U^2 + V^2, deg ", poldegree(f5), ": ", G(f5), "; real roots ", rr(f5));
\\ row E (T6): sigma(t) E(t^2) + r(t), sigma, E monic cubics, r linear
sig = x^3 + 2*x^2 - x/3 + 1/5; Ec = x^3 - 3/2*x^2 + 2/7*x - 1/3; rlin = 5/3*x - 2/11;
fE = sig*subst(Ec, x, x^2) + rlin;
print("row E sigma E(t^2) + r, deg ", poldegree(fE), ": ", G(fE), "; real roots ", rr(fE));
\\ general Bezier x Bezier: implicitise Bezier 1, substitute Bezier 2
X1 = t^3 - t/2 + 1/3; Y1 = 2*t^3 + t^2 - 3/5*t; \\ Bezier 1 (cubic polynomial curve)
imp = polresultant(X1 - x, Y1 - y, t);   \\ implicit equation F(x,y) of degree 3
X2 = 1/2*s^3 + s^2 - 2/7*s + 1/9; Y2 = -s^3 + 3/4*s^2 + s/5 - 1/3;
fBB = subst(subst(imp, x, X2), y, Y2); fBB = subst(fBB / pollead(fBB), s, x);
print("Bezier x Bezier, deg ", poldegree(fBB), ": ", G(fBB), "; real roots ", rr(fBB));
\\ row G: Y - Q(X), X = t^3 + a t^2 + b t, Y cubic, Q quartic
XG = x^3 + 2/3*x^2 - 5/4*x; YG = 3*x^3 - x^2 + 2/5*x - 7/3; QG = x^4 - 2*x^3 + 1/3*x^2 + 3/7*x - 1/2;
fG = YG - subst(QG, x, XG);
print("row G Y - Q(X), deg ", poldegree(fG), ": ", G(fG), "; real roots ", rr(fG));
\\ egg (census form) x graph y = Pg(x): N = (D - 2(Pg - y0))^2 - D^2 E, u = (x - l)/w, D = d0 + d1 u, E = 4u(1-u)
egg(Pg, d0, d1, l, w, y0) = my(u = (x - l)/w, D = d0 + d1*u); (D - 2*(Pg - y0))^2 - D^2*4*u*(1 - u);
fEq5 = egg(x^5 - x^3, 1, 1/3, -1/5, 2, 1/7);
print("egg x Q-quintic y = x^5 - x^3, deg ", poldegree(fEq5), ": ", G(fEq5), "; real roots ", rr(fEq5));
fEq5b = egg(x^5 - 2*x^4 + x^2/3 - x + 1/5, 1, 1/2, 1/3, 3/2, -1/7);
print("egg x general Q-quintic, deg ", poldegree(fEq5b), ": ", G(fEq5b), "; real roots ", rr(fEq5b));
fEq6 = egg(x^6 - x^4/2 + x^3/3 - 2*x + 1/5, 1, 1/2, 1/3, 3/2, -1/7);
print("egg x Q-sextic, deg ", poldegree(fEq6), ": ", G(fEq6), "; real roots ", rr(fEq6));
\\ row M2: Bezier x egg
eggXY(Xb, Yb, d0, d1, l, w, y0) = my(u = (Xb - l)/w, D = d0 + d1*u); (D - 2*(Yb - y0))^2 - D^2*4*u*(1 - u);
fM2 = eggXY(x^3 - x/2 + 1/3, 2*x^3 + x^2 - 3/5*x, 1, 1/3, -1/5, 2, 1/7);
print("row M2 Bezier x egg, deg ", poldegree(fM2), ": ", G(fM2), "; real roots ", rr(fM2));
\\ power curve y = c x^(p/q) x Bezier: Y^q - c^q X^p  (general Bezier), and through the origin (X = t X1, Y = t Y1)
{
foreach([[4,3],[5,2],[5,3],[7,2],[7,3],[3,2],[5,4]], pq, my(p = pq[1], q = pq[2]);
  my(Xb = x^3 - x/2 + 1/3, Yb = 2*x^3 + x^2 - 3/5*x + 1/4);
  my(f = Yb^q - 5/3*Xb^p);
  print("power y^", q, " = c x^", p, " x Bezier, deg ", poldegree(f), ": ", G(f), "; real roots ", rr(f));
  my(X1 = x^2 - x/2 + 1/3, Y1 = 2*x^2 + x - 3/5);
  my(g = (x*Y1)^q - 5/3*(x*X1)^p); g = g / x^valuation(g, x);
  print("   through origin, deg ", poldegree(g), ": ", G(g), "; real roots ", rr(g)));
}
\\ row I: Q-sextic graph y = s(x) x P-quartic graph rotated by an angle with cos = 3/5, sin = 4/5
{
my(sx = x^6 - x^4/2 + x^3/3 - 2*x + 1/5, Qr = z^4 - z^3/3 + 2*z^2 - z/5 + 1/7);
my(cc = 3/5, ss = 4/5);
\\ rotated quartic: points R(z, Qr(z)): X = cc z - ss Qr, Y = ss z + cc Qr; cross with Y = s(X)
my(Xr = cc*z - ss*Qr, Yr = ss*z + cc*Qr, f = subst(Yr - subst(sx, x, Xr), z, x));
print("row I Q-sextic x rotated P-quartic, deg ", poldegree(f), ": ", G(f), "; real roots ", rr(f));
}
\\ T2 odd engine t R(t^2) - e, R quartic (degree 9)
fT2 = x*subst(x^4 - 2*x^3 + x^2/3 - x/5 + 1/7, x, x^2) - 2/9;
print("T2 odd engine t R(t^2) - e, deg ", poldegree(fT2), ": ", G(fT2), "; real roots ", rr(fT2));
quit
