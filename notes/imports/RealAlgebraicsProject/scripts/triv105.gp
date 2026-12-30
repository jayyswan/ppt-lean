\\ Session 105: control member for S105.3: T_9 + x/3 + 1/5 is totally real with all roots in (-1,1) and group S_9 over Q.
f = polchebyshev(9) + x/3 + 1/5;
print(polgalois(f), "  real roots: ", polsturm(f), "  in (-1,1): ", polsturm(f,[-1,1]));
quit
