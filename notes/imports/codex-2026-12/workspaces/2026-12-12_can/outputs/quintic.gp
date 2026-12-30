f=x^5-7*x^3-2*x^2+8*x-1;
print("version ",version());
print(f);
print("irreducible ",polisirreducible(f));
print("real roots ",polsturm(f));
print("discriminants ",poldisc(f)," ",nfdisc(f));
print("group ",polgalois(f));
print("roots ",polrootsreal(f));
quit
