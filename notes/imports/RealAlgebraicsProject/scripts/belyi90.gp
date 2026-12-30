\\ belyi90.gp (session 90): the (2^4 1, 3^3, 7 1 1) Belyi map R = H^3/Q of degree 9.
H = x^3+8*x^2+40*x+48; G = x^4+12*x^3+84*x^2+280*x+504; Q = H^3 - x*G^2;
print("Q = ", Q);
print("R - 1 = x*G^2/Q check: ", H^3 - Q - x*G^2);
\\ Galois groups of fibres H^3 - t*Q over Q at rational t
{forstep(k=1,12,1, t = [2,3,5,7,-1,-2,1/2,1/3,-1/3,10,1/7,4][k];
  f = H^3 - t*Q; f = f/content(f);
  if(polisirreducible(f), g = polgalois(f); print("t = ", t, ": group ", g, "  real roots ", polsturm(f)),
     print("t = ", t, ": reducible ", factor(f)[,1]~)));}
\\ over Q(zeta_7)^+ : group should drop to PSL(2,8)
K = nfinit(y^3+y^2-2*y-1);
{for(k=1,3, t=[2,3,-1][k]; f = H^3 - t*Q; f=f/content(f);
  print("t = ", t, ": factors over Q(zeta7)+ : ", apply(poldegree, nffactor(K, f)[,1]~)));}
\\ real-root counts on the three real intervals
{for(k=1,6, t=[-100,-1/10,1/10,9/10,11/10,100][k]; print("t = ", t, ": real roots ", polsturm(H^3-t*Q)));}
