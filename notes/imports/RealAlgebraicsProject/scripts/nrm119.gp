mu=-543610095445099/37949324534733717;
N=6/(1+mu);
bnf=bnfinit(y^2+3,1);
r=bnfisnorm(bnf,N);
print(r);
e=lift(r[1]); X=polcoeff(e,0); Yc=polcoeff(e,1);
\\ element X + Yc*y with y^2=-3 : norm X^2+3Yc^2
print("X=",X," Y=",Yc," check:",X^2+3*Yc^2-N);
quit
