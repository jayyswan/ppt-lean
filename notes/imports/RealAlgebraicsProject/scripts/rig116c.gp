N = x^9 + 16/7*x^8 + 416/147*x^7 + 2944/1323*x^6 + 11264/9261*x^5 + 90112/194481*x^4 + 212992/1750329*x^3 + 81920/4084101*x^2 + 16384/9529569*x;
D = -16384/66706983*x^2 - 212992/1400846643*x - 2097152/29417779503;
\\ rescale x = 4u/21 to clear denominators
c = 4/21; Nu = subst(N,x,c*x)/c^9; Du = subst(D,x,c*x)/c^9;
Nu = Nu/content(Nu); print("Nu = ", Nu); print("Du = ", Du*content(subst(N,x,c*x)/c^9)/1);
k = polcoef(subst(N,x,c*x)/c^9,9)/polcoef(Nu,9); Du2 = Du/k; print("normalised: Nu - t*Du2, Du2 = ", Du2);
print("Nu factor: ", factor(Nu)); print("Nu - Du2: ", factor(Nu - Du2));
f(s) = Nu - s*Du2;
\\ real root counts along the real t-line; branch values are 0, 1, oo
w = [-1000,-100,-10,-3,-1,-0.5,-0.1,-0.01,0.01,0.1,0.3,0.5,0.7,0.9,0.99,1.01,1.1,2,5,10,100,1000];
for(i=1,#w, print1([w[i], #polrootsreal(f(w[i]))], " ")); print();
quit
