good(f, D, p, P) = { forprime(l = 3, P, if (D % l == 0, next);
   my(d = apply(poldegree, factormod(f, l)[,1]~));
   if (!(vecmax(d) <= 2 || #select(x -> x % p, d) == 0), return(0))); 1 };
f = x^6 + 49*x - 49; print("control x^6+49x-49 passes the S2 wr C3 filter: ", good(f, poldisc(f), 3, 600));
g = x^6 + 50*x - 49; print("x^6+50x-49 passes: ", good(g, poldisc(g), 3, 600));
quit
