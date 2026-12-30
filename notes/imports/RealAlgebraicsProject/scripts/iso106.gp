\\ iso106.gp (session 106, S106.1): isogeny transport control.
\\ E: y^2 = x^3 + x + 1 (j = 6912/31). Real 2-isogeny over K = Q(al), al^3 + al + 1 = 0 (Velu).
\\ Claim checked: Phi_11(X, j) and Phi_11(X, j') have the same factorisation type at every
\\ degree-1 prime of K of good reduction (the 11-isogeny Galois sets are isomorphic).
\\ Control: an unrelated j'' = j(y^2 = x^3 + 2x + 3) disagrees often.
default(parisize, 400000000);
A = 1; B = 1; jE = 1728*4*A^3/(4*A^3 + 27*B^2);
Phi = polmodular(11, , 'X, 'Y);          \\ Phi_11(X, Y)
Phi2 = polmodular(2, , 'X, 'Y);
al = Mod('a, 'a^3 + 'a + 1);
t = 3*al^2 + A; w = al*t; A2 = A - 5*t; B2 = B - 7*w;
jE2 = 1728*4*A2^3/(4*A2^3 + 27*B2^2);
print("j' = ", lift(jE2));
print("Phi_2(j', j) = ", subst(subst(Phi2, 'X, jE2), 'Y, jE));
jC = 1728*4*2^3/(4*2^3 + 27*3^2);
typ(f, p) = vecsort(apply(poldegree, factormod(lift(f), p)[,1]~));
agree = 0; disagree = 0; cagree = 0; tested = 0; ex = [];
{forprime(p = 13, 3000,
  if(p == 31, next);
  rts = polrootsmod('a^3 + 'a + 1, p);
  for(i = 1, #rts,
    r = lift(rts[i]);
    j2p = subst(lift(jE2), 'a, Mod(r, p));
    if(type(j2p) != "t_INTMOD", next);
    jp = Mod(numerator(jE), p) / Mod(denominator(jE), p);
    f1 = subst(subst(Phi, 'Y, jp), 'X, 'x);
    f2 = subst(subst(Phi, 'Y, j2p), 'X, 'x);
    f3 = subst(subst(Phi, 'Y, Mod(numerator(jC), p)/Mod(denominator(jC), p)), 'X, 'x);
    if(poldisc(f1) == 0 || poldisc(f2) == 0 || poldisc(f3) == 0, next);
    tested++;
    t1 = typ(f1, p); t2 = typ(f2, p); t3 = typ(f3, p);
    if(t1 == t2, agree++, disagree++; ex = concat(ex, [[p, r, t1, t2]]));
    if(t1 == t3, cagree++)))};
print("degree-1 primes tested: ", tested, "  same type for j, j': ", agree, "  different: ", disagree);
print("control j'': same type as j at ", cagree, " of ", tested);
if(#ex, print("first mismatches: ", ex[1..min(3,#ex)]));
quit
