\\ Independent check of deg Delta = 2d + 2g - 2 on hyperelliptic curves y^2 = f(x), deg f = 2g+1, D = d*infinity.
\\ Sections of L(d inf): h(x) + e(x) y, deg h <= d/2, deg e <= (d-2g-1)/2. x-coords of zeros: N = h^2 - e^2 f.
\\ On a random line s_a + l*s_b compute disc_x(N) in l and factor; remove Res_x(h,e)^2 (x does not separate (x0,+-y0)).
setrand(12345);
rnd() = random(41) - 20;
test(g, d) = {
  my(f = x^(2*g+1) - x + 1, dh = d\2, de = (d - 2*g - 1)\2, h, e, N, Dl, R, Q, F);
  h = sum(i = 0, dh, (rnd() + l*rnd()) * x^i);
  e = sum(i = 0, de, (rnd() + l*rnd()) * x^i);
  N = h^2 - e^2*f;
  Dl = poldisc(N, x);
  R = polresultant(h, e, x);
  Q = Dl / R^2;
  F = factor(Q);
  print("g=", g, " d=", d, "  deg_l disc=", poldegree(Dl, l), "  deg_l Res(h,e)^2=", 2*poldegree(R, l),
        "  remaining factors (deg,mult): ", vector(#F~, k, [poldegree(F[k,1], l), F[k,2]]),
        "  predicted 2d+2g-2=", 2*d + 2*g - 2);
};
test(2, 5); test(2, 6); test(2, 7); test(2, 8);
test(3, 7); test(3, 8); test(3, 9);
\\ Canonical class bookkeeping: K = pi^*O(-(d-g+1) + deg(Delta)/2)
for (g = 1, 4, for (d = 2*g+1, 2*g+4, print1("[g=",g,",d=",d,"] K coeff=", -(d-g+1) + (2*d+2*g-2)/2, "  "))); print();
