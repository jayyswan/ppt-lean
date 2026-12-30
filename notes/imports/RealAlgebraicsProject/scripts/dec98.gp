\\ Session 98: explicit decic pair for the calibration (one trinomial, one not). Usage: gp -q dec98.gp
default(parisize, 10^8);
{
foreach([x^10 - x - 1, x^10 - x^3 - 1], f,
  my(G = polgalois(f), D = poldisc(f));
  print(f, ": group ", G[4], ", real roots ", polsturm(f), ", disc ", D, " = ", factor(D)));
}
\\ Osada-type S_n trinomials x^n - x - 1 with a real root, n = 5..11
for(n = 5, 11, my(f = x^n - x - 1); print("x^", n, " - x - 1: ", polgalois(f)[4], ", real roots ", polsturm(f)));
quit
