\\ Session 93: unitary type of the Laurent family (Q with conjugate roots).
\\ sigma = w*(t - I)/(t + I), |w| = 1, t real.  chi_sigma over Q(I) with e_k = binom(10,k) (k <= 4),
\\ self-inversive: e_{10-k} = e10*conj(e_k), e10 = w0^2... take e10 = om^2, e5 = om*rho.
\\ The real decic in t: g(t) = chi(sigma(t))*(t+I)^10 / (normalising unit), must be real.
A = sum(k=0,4, (-1)^k*binomial(10,k)*x^(10-k));
As = sum(k=0,4, (-1)^k*binomial(10,k)*x^k);
om = (3+4*I)/5; rho = 37/2;
chi = A - om*rho*x^5 + om^2*As;
\\ conj(chi) reversed equals chi / e10 ?
print("self-inversive: ", simplify(polrecip(conj(chi))*om^2 - chi) == 0);
g = substpol(chi, x, (t-I)/(t+I)) * (t+I)^10;  g = simplify(g);
g = g / pollead(g);
print("g real: ", [imag(c) | c <- Vec(g)] == vector(11,i,0));
g = real(g);
print("g = ", g);
print("irreducible: ", polisirreducible(g), "  real roots: ", polsturm(g), "  galois: ", polgalois(g));
\\ line: y = alpha*(s-1) + conj(alpha)*(1/s - 1), s = sigma; work in Q(I)[t]/g with s = (t-I)/(t+I)
gc = g*(1+0*I);
sv = Mod((t-I)/(t+I), gc);
yv(al) = al*(sv-1) + conj(al)*(1/sv - 1);
y = yv(2 + 5*I);
cp = charpoly(y, X);
print("charpoly coefficients X^9..X^5: ", vector(5,j, polcoeff(cp, 10-j, X)));
print("charpoly has real coefficients: ", [imag(c) | c <- Vec(cp)] == vector(11,i,0));
\\ quintic in kappa = conj(al)/al: Tr y^5 for y = al*(s-1)(s-kap)/s
P5 = 5*om*rho - 1250;  \\ P_5 = 5*e5 - 1250 from the split computation, e5 = om*rho
kap5 = -(P5-10)/(conj(P5)-10);
print("|kappa^5| = ", abs(kap5));
quit
