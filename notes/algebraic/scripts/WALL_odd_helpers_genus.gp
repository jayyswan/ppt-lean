\\ Wall-Odd-Helpers: check of Lemma G (genus theory) on small cases.
\\ Claim: K totally real, h^+(K) odd, J real cyclic of degree 2^r ramified only at q,
\\ q inert in K  ==>  h^+(KJ) odd.  Control: q split in K can give h^+(KJ) even.
\\ Class groups via bnfinit are GRH-conditional: this is a [numerical] check of a proof step.
default(parisize, 10^9);
hplus(f) = { my(b = bnfinit(f, 1)); bnfnarrow(b)[1]; }
\\ totally real S_5 quintics with odd narrow class number
Ks = [];
{
forvec(c = [[-6,6],[-6,6],[-6,6],[-6,6]],
  my(f = x^5 - 5*x^3 + c[1]*x^3 + c[2]*x^2 + c[3]*x + c[4]);
  if (#Ks >= 2, break);
  if (polisirreducible(f) && polsturm(f) == 5 && polgalois(f)[1] == 120,
    my(g = polredabs(f), h = hplus(g));
    if (h % 2 == 1 && !setsearch(Set(Ks), g), Ks = concat(Ks, [g]))));
}
print("K list (S5, totally real, h+ odd): ", Ks);
{
for (i = 1, #Ks,
  my(K = Ks[i], nK = nfinit(K));
  print("K = ", K, "  disc = ", nK.disc, "  h+(K) = ", hplus(K));
  my(cnt_in = 0, cnt_sp = 0);
  forprime (q = 5, 400,
    if (q % 4 != 1, next);
    my(dec = idealprimedec(nK, q), inert = (#dec == 1 && dec[1].f == 5));
    my(split = (#dec >= 2));
    if (!(inert || split), next);
    if (inert && cnt_in >= 3, next);
    if (split && cnt_sp >= 3, next);
    my(F = polredbest(polcompositum(K, x^2 - q)[1]), h = hplus(F));
    print("  q = ", q, if(inert, " inert", Str(" split, #primes=", #dec)), "  J=Q(sqrt q): h+(KJ) = ", h, if(h%2, " odd", " EVEN"));
    if (inert, cnt_in++, cnt_sp++));
  \\ one cyclic quartic case: q = 1 mod 8, inert
  forprime (q = 17, 400,
    if (q % 8 != 1, next);
    my(dec = idealprimedec(nK, q));
    if (!(#dec == 1 && dec[1].f == 5), next);
    my(J = polsubcyclo(q, 4));
    if (type(J) == "t_VEC", J = J[1]);
    my(F = polredbest(polcompositum(K, J)[1]));
    print("  q = ", q, " inert, J cyclic quartic ", J, " totally real: ", polsturm(J)==4, "  h+(KJ) = ", hplus(F));
    break));
}
