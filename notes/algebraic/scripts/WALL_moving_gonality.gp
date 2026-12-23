\\ Infinite order of the generating points in WALL_moving_gonality.py, by specialisation.
\\ If P were torsion of order N over Q(t), its specialisation at a smooth fibre would have order dividing N.
\\ So one specialisation of infinite order shows P has infinite order.
\\ N2: E_a : y^2 = x^3 + a x^2 - 4x - 4a,  a(mu) = (3mu^4+16mu^3+16mu^2-1)/mu^2,
\\     P = (-2mu(mu+4), -2(mu^2+4mu-1)(mu^2+4mu+1)/mu).
for(m0 = 2, 4, \
  a = (3*m0^4+16*m0^3+16*m0^2-1)/m0^2; E = ellinit([0, a, 0, -4, -4*a]); \
  P = [-2*m0*(m0+4), -2*(m0^2+4*m0-1)*(m0^2+4*m0+1)/m0]; \
  if(!ellisoncurve(E, P), error("N2 point not on curve")); \
  print("N2 mu=", m0, " disc!=0: ", E.disc != 0, "  order(P)=", ellorder(E, P), "  height=", ellheight(E, P)));
\\ N3: E : Y^2 = (x - a)(x^2 - 4c),  c = lam/4,  a = -(4lam^2 - lam - 4)/4,  P = (-2(lam-1), -(4lam^2-9lam+4)/2).
for(l0 = 2, 4, \
  c = l0/4; a = -(4*l0^2 - l0 - 4)/4; E = ellinit([0, -a, 0, -4*c, 4*a*c]); \
  P = [-2*(l0-1), -(4*l0^2-9*l0+4)/2]; \
  if(!ellisoncurve(E, P), error("N3 point not on curve")); \
  print("N3 lam=", l0, " disc!=0: ", E.disc != 0, "  order(P)=", ellorder(E, P), "  height=", ellheight(E, P)));
quit;
