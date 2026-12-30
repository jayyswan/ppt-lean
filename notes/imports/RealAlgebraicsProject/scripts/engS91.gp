\\ engS91.gp (session 91): Engine S (T7) in the t = tan(theta/2) chart.
\\ F(t) = (1+t^2)^p * (A cos p th + B sin p th + C cos q th + D sin q th + E).
\\ Checks: deg F = 2p generically; the theta = pi root (E = -(-1)^p A - (-1)^q C) drops the degree to 2p-1;
\\ all roots real when |C|+|D|+|E| < sqrt(A^2+B^2) (Sturm counts, exact over Q).
\\ Run: gp -q engS91.gp
Fpol(p,q,A,B,C,D,E) = {
  my(u = (1+I*t)^(2*p), v = (1+I*t)^(2*q));
  A*real(u) + B*imag(u) + (1+t^2)^(p-q)*(C*real(v) + D*imag(v)) + E*(1+t^2)^p;
}
chk(p,q,A,B,C,D,E) = {
  my(F = Fpol(p,q,A,B,C,D,E), ok = (abs(C)+abs(D)+abs(E))^2 < A^2+B^2);
  printf("p=%d q=%d (A,B,C,D,E)=%s  deg=%d  real roots=%d  squarefree=%d  irreducible=%d  dominance=%d\n",
    p, q, [A,B,C,D,E], poldegree(F), polsturm(F), issquarefree(F), polisirreducible(F), ok);
  F;
}
\\ generic all-real members (degree 2p)
chk(5,1, 0,1, 1/5,1/7,1/9);
chk(5,3, 0,1, 1/5,1/7,1/9);
chk(7,2, 0,1, 1/5,1/7,1/9);
chk(5,2, 1,1, 1/5,1/7,1/9);
\\ odd degree via the theta = pi root: E = -(-1)^p A - (-1)^q C
oddE(p,q,A,C) = -(-1)^p*A - (-1)^q*C;
chk(5,1, 1/10,1, 1/10,0, oddE(5,1,1/10,1/10));   \\ the plan's example
chk(5,3, 1/10,1, 1/10,0, oddE(5,3,1/10,1/10));
chk(5,1, 1/10,1, 1/7,1/11, oddE(5,1,1/10,1/7));
chk(5,2, 1/10,1, 1/7,1/11, oddE(5,2,1/10,1/7));  \\ q even
chk(4,1, 1/10,1, 1/7,1/11, oddE(4,1,1/10,1/7));  \\ p even
chk(6,1, 1/10,1, 1/7,1/11, oddE(6,1,1/10,1/7));
chk(9,2, 1/10,1, 1/7,1/11, oddE(9,2,1/10,1/7));
\\ Galois groups of a decic and an odd member (degree <= 11 with galdata)
F10 = Fpol(5,1, 0,1, 1/5,1/7,1/9); print("decic (5,1) Galois group: ", polgalois(F10*denominator(content(F10))));
F9 = Fpol(5,1, 1/10,1, 1/7,1/11, oddE(5,1,1/10,1/7)); print("nonic (5,1) odd member Galois group: ", polgalois(F9*denominator(content(F9))));
F11 = Fpol(6,1, 1/10,1, 1/7,1/11, oddE(6,1,1/10,1/7)); print("degree-11 (6,1) odd member Galois group: ", polgalois(F11*denominator(content(F11))));
quit
