\\ Check j = (t^2+5t+13)(t^4+7t^3+20t^2+19t+1)^3 / t for t = 13 eta(13 tau)^2/eta(tau)^2,
\\ and j - 1728 = (t^2+6t+13)(t^6+10t^5+46t^4+108t^3+122t^2+38t-1)^2 / t.
default(seriesprecision, 60);
N = 60;
e1 = eta(q + O(q^N));            \\ prod (1-q^n), without q^(1/24)
e13 = subst(e1, q, q^13);
t = 13*q*(e13/e1)^2;
E4 = 1 + 240*sum(n=1, N, sigma(n,3)*q^n) + O(q^N);
D = q*e1^24;
j = E4^3/D;
A = t^2+5*t+13; B = t^4+7*t^3+20*t^2+19*t+1;
C = t^2+6*t+13; S = t^6+10*t^5+46*t^4+108*t^3+122*t^2+38*t-1;
print("j identity residual valuation: ", valuation(j - A*B^3/t, q), " (precision ", N, ")");
print("j-1728 identity residual valuation: ", valuation(j - 1728 - C*S^2/t, q));



Ax = x^2+5*x+13; Bx = x^4+7*x^3+20*x^2+19*x+1;
Cx = x^2+6*x+13; Sx = x^6+10*x^5+46*x^4+108*x^3+122*x^2+38*x-1;
print("G - 1728x - C S^2 = ", Ax*Bx^3 - 1728*x - Cx*Sx^2);
print("G = ", Ax*Bx^3);
