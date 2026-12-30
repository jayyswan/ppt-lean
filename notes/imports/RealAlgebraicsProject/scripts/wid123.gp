\\ wid123.gp (session 123): weighted ideal census of a row's coefficient locus R, by interpolation mod p.
\\ A row member is a monic nonic; centre it and write it x^9 + a2 x^7 + ... + a9 (a_k has weight k).
\\ dim I(R)_w = dim kernel of [weighted monomials of weight w evaluated at sampled members].
\\ By the reduction lemma (S123.1) the lowest degree of a form in the ideal of the Tschirnhaus variety
\\ V_R in P(K^0) equals the lowest weight w with I(R)_w nonzero.
\\ Usage: read("wid123.gp"); census(S, Wmax, npts)  (S = graph polynomial in x; member = degree-9 factor
\\ of S(X(t)) - Y(t) for random cubics X, Y over F_pr: row "cubic Bezier x graph of S").
default(parisize, 400000000);
pr = 1000003;

{wmon(w) = my(L = List());
  forvec(e = vector(8, k, [0, w \ (k+1)]), if(sum(k = 1, 8, (k+1)*e[k]) == w, listput(L, e)));
  Vec(L)}

{member(S) = my(X, Y, F, fa, fl, n, g);
  while(1,
    X = sum(i = 0, 3, Mod(random(pr), pr)*'t^i); Y = sum(i = 0, 3, Mod(random(pr), pr)*'t^i);
    F = subst(S, 'x, X) - Y; F = F/pollead(F);
    if(poldegree(F) == 9, return(F));
    fa = factor(F); fl = List();
    for(i = 1, #fa~, for(j = 1, fa[i,2], listput(fl, fa[i,1])));
    fl = Vec(fl); n = #fl;
    forsubset(n, s, if(sum(k = 1, #s, poldegree(fl[s[k]])) == 9,
      g = prod(k = 1, #s, fl[s[k]]); return(g))))}

{coords(f) = my(g = subst(f, 't, 't - polcoeff(f, 8)/9));
  vector(8, k, polcoeff(g, 9 - (k+1)))}

{census(S, Wmax, npts) = my(P, res = List(), M, A, kd);
  P = vector(npts, i, coords(member(S)));
  for(w = 2, Wmax,
    M = wmon(w);
    if(#M > npts - 20, print("w=", w, ": too few points"); break);
    A = matrix(npts, #M, i, j, prod(k = 1, 8, P[i][k]^M[j][k]));
    kd = #matker(A);
    listput(res, [w, #M, kd]);
    if(kd > 0, print("  w=", w, " monomials ", #M, " kernel dim ", kd)));
  print("  done to weight ", Wmax);
  P}
