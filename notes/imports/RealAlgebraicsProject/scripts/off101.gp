\\ off101.gp (session 101): generic groups of offset rows (offset of a cubic Bezier by d, crossed with a line or a graph).
\\ Crossing condition L(z(t)) + d (grad-term)/|z'(t)| = 0, squared: L(z)^2 |z'|^2 - d^2 (X' a + ... )^2.
\\ Run: gp -q off101.gp
default(parisize, 4*10^8);
grp(f) = if(!polisirreducible(f), Str("reducible ", apply(poldegree, factor(f)[,1]~)), my(g = polgalois(f/content(f))); Str(g[4], " order ", g[1]));
pat(f, p) = my(F = factormod(f, p)[,1]); vecsort(vector(#F, i, poldegree(F[i])));
snTest(f, B = 20000) = {
  if(!polisirreducible(f), return(Str("reducible ", apply(poldegree, factor(f)[,1]~))));
  f = f / content(f); my(n = poldegree(f), d = poldisc(f) * pollead(f), a = 0, b = 0, c = 0);
  forprime(p = 3, B, if(d % p == 0, next);
    my(v = pat(f, p));
    if(!a && #v == 1, a = p);
    if(!b && #v == 2 && v[1] == 1 && v[2] == n - 1, b = p);
    if(!c && #select(x -> x == 2, v) == 1 && #select(x -> x % 2 == 0, v) == 1, c = p);
    if(a && b && c, break));
  if(a && b && c, Str("S_", n, " (Dedekind)"), Str("INCONCLUSIVE ", [a, b, c]));
}
G(f) = if(poldegree(f) <= 11, grp(f), snTest(f));
X = x^3 - x/2 + 1/3; Y = 2*x^3 + x^2 - 3/5*x + 1/4; Xp = deriv(X); Yp = deriv(Y); d = 2/7;
\\ offset point: (X, Y) + d (-Yp, Xp)/|z'|. Line y = al x + be: (Y - al X - be) + d (Xp + al Yp)/|z'| = 0
al = 3/5; be = -1/3;
f1 = (Y - al*X - be)^2*(Xp^2 + Yp^2) - d^2*(Xp + al*Yp)^2;
print("offset Bezier x line, deg ", poldegree(f1), ": ", G(f1), "; real roots ", polsturm(f1));
\\ graph y = h(x), h a Q-quadratic: Y + d Xp/s - h(X - d Yp/s) = 0, s = |z'|; clear s by norm from Q(t)(s)
h(u) = u^2/3 - u + 1/5;
{
my(S = 'S, e = (Y + d*Xp/S) - h(X - d*Yp/S)); e = numerator(e*S^2);
\\ e is a polynomial in S of degree 2; substitute S^2 = Q and take the norm A^2 Q - B^2 form
my(Q = Xp^2 + Yp^2, ev = substpol(e, S^2, Q)); my(A = polcoef(ev, 1, S), B = polcoef(ev, 0, S));
my(f2 = B^2 - A^2*Q);
print("offset Bezier x Q-quadratic graph, deg ", poldegree(f2), ": ", G(f2), "; real roots ", polsturm(f2));
}
\\ offset of a parabola (t, t^2) by d crossed with a cubic Bezier is degree 6 in s (P-quartic-type); skip.
quit
