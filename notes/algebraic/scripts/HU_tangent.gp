\\ Humbert class test: for points P1=(s1,w1), P2=(s2,w2) on eps*w^2 = f(x),
\\ find quadratics c with f - eps*c^2 = (x-s1)(x-s2)(x-s)(x-q)^2.
\\ Then (s-theta) = (s1-theta)(s2-theta) in K^x / F^x K^x2.
f = x^5 - 5*x^3 + x^2 + 3*x - 1;
K = nfinit(subst(f,x,y));
\\ v in Q^x K^x2 ?  The only candidate rational factor is r = core(N(v)).
sqclass(v) = {
  my(n = norm(Mod(v, K.pol)), r = core(numerator(n)*denominator(n)));
  #nfroots(K, x^2 - r*v) > 0;
}
tangent(s1,w1,s2,w2,eps) = {
  my(c = w1*(x-s2)/(s1-s2) + w2*(x-s1)/(s2-s1) + L*(x-s1)*(x-s2), g);
  g = simplify((f - eps*c^2) / ((x-s1)*(x-s2)));
  [poldisc(g, x), g, c];
}
report(s1,w1,s2,w2,eps) = {
  my(r = tangent(s1,w1,s2,w2,eps), D = r[1], fa, u = (s1-y)*(s2-y));
  print("== s1=",s1," w1=",w1," s2=",s2," w2=",w2," eps=",eps,
        "   u trivial over Q: ", sqclass(u));
  D = subst(D, L, t);
  fa = factor(D);
  for(i=1, #fa~, my(p = fa[i,1], d = poldegree(p), nr = #polrootsreal(p));
    print("   factor deg ", d, " mult ", fa[i,2], " real roots ", nr,
      if(d<=11 && d>=3, Str(" gal ", polgalois(p)[4]), ""), "  ", if(d<=2, p, "")));
}
report(-1, 1, 2, 1, 1);
report(-1, 1, 2, -1, 1);
report(0, 1, 1, 1, -1);
report(0, 1, 1, -1, -1);
\\ admissible nontrivial classes on the twist -w^2 = f, using the point (-9/4, 59/32) (s < theta_1)
report(-9/4, 59/32, 0, 1, -1);
report(-9/4, 59/32, 0, -1, -1);
report(-9/4, 59/32, 1, 1, -1);
report(-9/4, 59/32, 1, -1, -1);
