\\ elementary Galois certificate: factor degrees mod small primes
f = x^10 - 4*x^9 - 2*x^8 + 23*x^7 - 11*x^6 - 40*x^5 + 30*x^4 + 21*x^3 - 18*x^2 + 1;
D = poldisc(f); print("disc(f) = ", factor(D), "  issquare: ", issquare(D));
forprime(p=2, 200, if(D%p, my(F=factormod(f,p)[,1]); print(p, ": ", vecsort(apply(poldegree, F~)))));
quit
