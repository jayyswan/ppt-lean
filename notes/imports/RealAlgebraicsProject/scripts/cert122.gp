\\ Session 122: exact certificate for the F-rational model Z_{2/3}: l' = X*Bt^2/At^2, F = Q(t), t^2 = 169971 = 3*53*1069
X; l; L;
T=t^2-169971;
w=Mod(t,T);
mu0=-543610095445099/37949324534733717;
p=1/(2*(1+mu0));
A=X^4+((1085669774/1016415783)+(-734657980/1086548472027)*w)*X^3+((35105936647015242197/81806297478724207566)+(-63760155075788570/122709446218086311349)*w)*X^2+((6222832292914378078676702257/83149211906168391274250414178)+(-5419451407014710223740169847/44443253763847005136086846378141)*w)*X+((9482451686192845897207536263835847891201/2168295579525516039244835208837067132771344)+(-737670093668752753118170333205751325/90345649146896501635201467034877797198806)*w);
B=X^4+((17287886/12548343)+(-9094988/13414178667)*w)*X^3+((691074317085501797/1009954289860792686)+(-1104732130132330/1514931434791189029)*w)*X^2+((154138449694561363911742513/1026533480323066558941363138)+(-127224785215370954752547795/548682145232679075754158597261)*w)*X+((3949375962595937483218465749202768801/330482484305062648871335956231834649104)+(-307234524643378905921770234571325/13770103512710943702972331509659777046)*w);
f(l0)=X*B^2-l0*A^2;
\\ (1) disc_X has degree <= 16 in l (linear in l coefficients); agreement with c*l^4*(l^2-l+p)^4 at 17 rational points proves the identity
c0=0; ok=1; for(k=1,17, l0=k/7+1/3; dv=poldisc(f(l0),X); r=dv/(l0^4*(l0^2-l0+p)^4); if(k==1,c0=r, if(r!=c0, ok=0))); print("(1) disc_X = c*l^4*(l^2-l+p)^4 [17 points]: ",ok,"   c = ",c0);
\\ (2) local types at the outer pair, exactly: over F(L), L^2-L+p=0, write everything in the absolute field Q(y)
Kp=rnfequation(nfinit(T), subst(L^2-L+p,L,x),1); P2=Kp[1]; tY=Kp[2]; k=Kp[3]; \\ y = x + k*t, x the root of L^2-L+p
toY(e)=subst(lift(e),t,tY);
Ay=substpol(toY(A),y,y)*Mod(1,P2); By=toY(B)*Mod(1,P2);
Ly=Mod(y,P2)-k*tY;
fo=X*By^2-Ly*Ay^2; g1=gcd(fo,deriv(fo,X)); g2=gcd(g1,deriv(deriv(fo,X),X)); print("(2) outer value: deg gcd(f,f') = ",poldegree(g1,X),", deg gcd(f,f',f'') = ",poldegree(g2,X),", deg gcd(f,f',f'',f''') = ",poldegree(gcd(g2,deriv(deriv(deriv(fo,X),X),X)),X));
\\ (3) roots of At, Bt at both real embeddings of F
for(e=1,2, s=if(e==1,1,-1)*sqrt(169971); Ar=real(polroots(subst(lift(A),t,s))); Br=real(polroots(subst(lift(B),t,s))); print("(3) embedding ",e,": At ",apply(z->precision(z,15),Ar),"  Bt ",apply(z->precision(z,15),Br)));
\\ (4) the S119.5 Q-points: tau = l'+p/l' = 1+(4p-1)/H; l' in F
H=-7540768635855062/18702857219644309; tau=1+(4*p-1)/H; dd=tau^2-4*p; print("(4) tau = ",tau,"; (tau^2-4p)/169971 a square: ",issquare(dd/169971));
quit
