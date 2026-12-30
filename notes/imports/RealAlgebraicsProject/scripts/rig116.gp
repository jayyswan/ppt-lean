\\ rigid (2^4 1, 3^3, 7 1 1) nonic, from the Groebner basis of rig116.sing
w = Mod(y, y^4 - 128/3087);  \\ b0
b0 = w; b1 = 35/4*b0^2; b2 = 147/8*b0^3; a3 = 3/2*b2; a1 = 35/6*b0;
a2 = -1/2*a1^2 + 3*b2*b1*b0 + 1/2*b1^3 + 3/2*b0^2;
A = x^4+a3*x^3+a2*x^2+a1*x+1; B = x^3+b2*x^2+b1*x+b0;
N = x*A^2; D = N - B^3;
print("deg D = ", poldegree(lift(D),x));
\\ try rescalings x -> lam*u to get rational coefficients of R(lam u) = N(lam u)/D(lam u), normalised
for(e=-3,3, lam = b0^e; Nl = subst(N,x,lam*x); Dl = subst(D,x,lam*x); c = polcoef(Nl,9,x); Nl/=c; Dl/=c; \
   ok = 1; for(k=0,9, if(poldegree(lift(polcoef(Nl,k,x)),y)>0, ok=0)); for(k=0,2, if(poldegree(lift(polcoef(Dl,k,x)),y)>0, ok=0)); \
   print("e=",e," rational: ", ok); if(ok, NN = apply(z->lift(z), Nl); DD = apply(z->lift(z),Dl); break));
print("N = ", NN); print("D = ", DD);
f(t) = NN - t*DD;
\\ checks: fibre types
print("t=0: ", factor(f(0))[,2]~, "  t=oo: deg D ", poldegree(DD));
g1 = NN - DD; print("N - D factor: ", factor(g1));
\\ Galois group of a generic member
t0 = 3/7; F = f(t0); print("irreducible at 3/7: ", polisirreducible(F));
\\ real roots as t varies over R: scan
v = vector(41, i, -10 + (i-1)/2); 
for(i=1,#v, tt=v[i]; print1([tt, #polrootsreal(f(tt))], " ")); print();
