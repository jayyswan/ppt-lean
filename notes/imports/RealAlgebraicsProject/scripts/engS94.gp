\\ engS94.gp (session 94, S94.1): Engine S (5,1) <=> zeta = (1+it)/(1-it) has charpoly support {0,4,5,6,10}.
\\ f(t) = (1+t^2)^5 (A cos5th + B sin5th + C costh + D sinth + E), t = tan(th/2).
F5 = (1+I*t)^10; F1 = (1+I*t)^2*(1+t^2)^4;
f = A*real(F5) + B*imag(F5) + C*real(F1) + D*imag(F1) + E*(1+t^2)^5;
G = substpol(f, t, 0); 
G = sum(k=0,10, polcoef(f,k,t)*((x-1)/I)^k*(x+1)^(10-k));
print("support of G in x: ", select(k->polcoef(G,k,x)!=0, [0..10]));
print("x^10 coeff: ", polcoef(G,10,x), "   x^0 coeff: ", polcoef(G,0,x));
\\ converse: general h(t) = sum a_k t^k (real a_k); 6 real conditions = Re/Im of coeffs of x^9,x^8,x^7
va = [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10];
H = sum(k=0,10, va[k+1]*((x-1)/I)^k*(x+1)^(10-k));
cond = []; for(j=7,9, c=polcoef(H,j,x); cond=concat(cond,[real(c),imag(c)]));
M = matrix(6,11,r,k, polcoef(cond[r], 1, va[k]));
print("rank of the 6 real conditions on (a0..a10): ", matrank(M));
\\ kernel should be the span of the 5 Engine S basis polynomials
B = [real(F5), imag(F5), real(F1), imag(F1), (1+t^2)^5];
BM = matrix(11,5,k,j, polcoef(B[j],k-1,t));
print("Engine S basis inside kernel: ", M*BM == 0, "   dim kernel = ", 11-matrank(M), "   rank basis = ", matrank(BM));
quit
