Nu = 4*x^9 + 48*x^8 + 312*x^7 + 1288*x^6 + 3696*x^5 + 7392*x^4 + 10192*x^3 + 8820*x^2 + 3969*x;
Du = -108*x^2 - 351*x - 864;
print(polgalois(Nu-3/7*Du));print(polgalois(Nu-2*Du));
quit
