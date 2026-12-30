Nu = 4*x^9 + 48*x^8 + 312*x^7 + 1288*x^6 + 3696*x^5 + 7392*x^4 + 10192*x^3 + 8820*x^2 + 3969*x;
Du = -108*x^2 - 351*x - 864;
for(i=1,3, s=[-1,1/2,2][i]; print("t=",s," exact real roots: ", #polrootsreal(Nu - s*Du)));
print("Du disc ", poldisc(Du));
P = Nu - y*Du; dd = polresultant(P, deriv(P,x), x); print(factor(dd));
quit
