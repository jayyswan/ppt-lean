\\ WALL_escape_torsion.gp -- proof-step checks for notes/algebraic/Wall-Toolkit-Escape.md (2026-12-23)
\\ Test object of the (T) line: E : y^2 = x^3 + x + 1, j = 6912/31.
\\ (a) identities used in Theorem B / Lemma D (numerical, 100 digits), t = omega1/l (real l-torsion):
\\     e(t) := zeta(t) - eta(t) = -((l-1) zeta((l-1)t) - (l-1)^2 zeta(t)) / (l(l-1))
\\          = explicit rational function of the coordinates of t via psi_{l-1} (PARI elldivpol)
\\     L(w) := l zeta(l w) - l^2 zeta(w)  (= psi_l'/psi_l);   L(w+t) - L(w) = -l^2 g(w,t),
\\     g(w,t) := zeta(w+t) - zeta(w) - eta(t);   f0 = -(c/l^2) L(. - p) solves f0(P+t)-f0(P) = c g(P-p,t)
\\ (b) mod-11 image of E contains SL_2(F_11): no rational 11-isogeny (Borel excluded), Frobenius
\\     elements excluding the normalisers of split / non-split Cartan subgroups and the exceptional groups.
default(realprecision, 100);
E = ellinit([0,0,0,1,1]);
print("j = ", E.j, "   conductor = ", ellglobalred(E)[1]);
w1 = E.omega[1]; eta1 = elleta(E)[1];
print("omega1 = ", w1);
z = u -> ellzeta(E, u);
\\ PARI elldivpol: psi_n = f_n (n odd), psi_n = f_n / psi_2 = f_n/(2y) (n even; checked numerically: f_2 = (2y)^2);
\\ x = wp(z), y = wp'(z)/2, dx/dz = 2y, dy/dz = 3x^2+1, so for l-1 even
\\ e(t) = -(1/(l(l-1))) * d/dz log psi_{l-1} = -(1/(l(l-1))) * (2y f'(x)/f(x) - (3x^2+1)/y)
{
for (i = 1, 2,
  l = [5, 11][i];
  t = w1/l; e = z(t) - eta1/l;
  e2 = -((l-1)*z((l-1)*t) - (l-1)^2*z(t))/(l*(l-1));
  Pt = ellztopoint(E, t); X = Pt[1]; Y = Pt[2];
  f = elldivpol(E, l-1);
  e3 = -(2*Y*subst(deriv(f), x, X)/subst(f, x, X) - (3*X^2 + 1)/Y)/(l*(l-1));
  w = 0.3123 + 0.2177*I;
  L = (u -> l*z(l*u) - l^2*z(u));
  g = z(w + t) - z(w) - eta1/l;
  r1 = abs(e - e2); r1b = abs(e - e3); r2 = abs(L(w + t) - L(w) + l^2*g);
  c = 0.77; p = 0.11 - 0.05*I; P = 0.41 + 0.13*I;
  f0 = (u -> -(c/l^2)*L(u - p));
  gg = z(P - p + t) - z(P - p) - eta1/l;
  r3 = abs(f0(P + t) - f0(P) - c*gg);
  printf("l=%d: e(t)=%.15g  |e-e_zeta|=%.3g  |e-e_divpol|=%.3g  |L(w+t)-L(w)+l^2 g|=%.3g  |f0(P+t)-f0(P)-c g|=%.3g\n", l, real(e), r1, r1b, r2, r3);
);
}
\\ (b) mod-11 image
{
default(realprecision, 38);
iso = ellisomat(E);
print("isogeny class matrix (ellisomat): ", iso[2]);
l = 11; pns = 0; psp = 0; pbig = 0;
forprime(p = 3, 5000, if (496 % p == 0 || p == l, next);
  a = ellap(E, p); D = (a^2 - 4*p) % l;
  if (a % l != 0 && D != 0,
     if (kronecker(D, l) == 1, if (!pns, pns = p), if (!psp, psp = p)));
  M = Mod([0, -p; 1, a], l); k = 1; N = M;
  while (N[1,2] != 0 || N[2,1] != 0 || N[1,1] != N[2,2], N = N*M; k++);
  if (k >= 6 && !pbig, pbig = p);
);
print("Frobenius with a_p != 0 and a_p^2-4p nonzero square mod 11 (excludes N(C_ns)): p = ", pns);
print("Frobenius with a_p != 0 and a_p^2-4p non-square mod 11 (excludes N(C_s)):      p = ", psp);
print("Frobenius of projective order >= 6 (excludes A4, S4, A5):                     p = ", pbig);
}
