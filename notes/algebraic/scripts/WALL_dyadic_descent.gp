\\ Run from the repository root with PARI/GP 2.17.3
\\ gp -fq -s 256M notes/algebraic/scripts/WALL_dyadic_descent.gp < /dev/null
\\ Wall-Dyadic-Descent, sections 1-6. Each input is a counterexample test.
\\ Neither the compositum's class group nor its regulator is assumed known.
read("notes/algebraic/scripts/WALL_dyadic_units.gp");
check(ok,msg)=if(!ok,error(msg));
tri(n,k)={my(p=x-1,q=1,t);for(i=2,n,t=p;p=(x-bittest(k,i-2))*p-q;q=t);p};
coords(P,n)=Vecrev(liftall(P),n)~;
\\ qth power in O_K/4 is Teichmuller, and a^(2*q-2) = 1.
lam(f,A,B,{j=0})={
 my(n=poldegree(f),q=2^n,a=Mod(A*Mod(1,4),f),b=Mod(B*Mod(1,4),f)*a^(2*q-3),e=liftall(a^(q-1)-1)/2,h=liftall(b-b^q)/2,c=liftall(b));
 if(denominator([e,h])!=1,error("nonunit"));
 coords(Mod((e+h^2+c^6+c+c^2+c^4+j*c^2)*Mod(1,2),f),n)
};
\\ Second implementation. Scale by an even power and multiply by local
\\ representatives with prescribed pi coefficient. Remove the last pi
\\ coefficient by a square, leaving a scalar 1+2*e modulo 4.
byProducts(f,A,B,j)={
 my(n=poldegree(f),T=Mod(x*Mod(1,4),f),a=Mod(A*Mod(1,4),f),b=Mod(B*Mod(1,4),f));
 my(v=a^(2^n-2));a*=v;b*=v;
 my(M=Mat(vector(n,i,coords(T^(2*i-2),n)))*Mod(1,2),z=lift(M^-1*coords(b,n)));
 for(i=1,n,if(z[i],
   my(r=(-1)^j*T^(2*i-2),u=1-2*r*(1+r));
   [a,b]=[a*u+2*b*r,b*u+a*r]));
 my(h=liftall(b)/2);
 check(denominator(h)==1,"failed to clear residue");
 [a,b]=[a*(1+2*h^2)+4*b*h,b*(1+2*h^2)+2*a*h];
 check(b==0 && denominator(liftall(a-1)/2)==1,"square correction");
 coords(liftall(a-1)/2,n)
};

\\ These routines were used only for finding candidate unit columns.
\\ For discovery call getunits(tri(9,33)) or getunits(tri(17,16)).
getunits(f)={
 my(n=poldegree(f),g,t,p,k);[g,t,p,k]=polcompositum(f,x^2-2,3);
 my(b=bnfinit(g,1),U=concat([Mod(-1,g)],b.fu));
 my(M=Mat(vector(2*n,i,coords(t^((i-1)%n)*p^((i-1)\n),2*n))));
 my(C=M^-1*Mat(apply(u->coords(u,2*n),U)));
 if(denominator(C)!=1,error("nonintegral unit coordinates")); C
};

\\ Take dyadic brackets, using floating roots only as guides.
\\ All assertions below use integers or exact rational arithmetic.
brackets(f)={
 my(n=poldegree(f),z=polrootsreal(f),d=2^80,R=vector(n));
 check(#z==n,"root count");
 for(i=1,n,
   my(a=floor(d*z[i])/d,b=a+1/d);
   check(subst(f,x,a)*subst(f,x,b)<0,"root bracket");
   if(i>1,check(R[i-1][2]<a,"overlap"));
   R[i]=[a,b]);
 R
};
sg(P,R)={
 my(a=0,b=0);
 forstep(j=poldegree(P),0,-1,
   my(c=polcoef(P,j),v=[a*R[1],a*R[2],b*R[1],b*R[2]]);
   a=c+vecmin(v); b=c+vecmax(v));
 check(a*b>0,"ambiguous sign");sign(a)
};
unitSign(A,B,R)={
 my(n=#R,C=A^2-2*B^2,S=vector(2*n));
 for(i=1,n,
   my(t=sg(C,R[i]),s=if(t>0,sg(A,R[i]),sg(B,R[i])));
   S[i]=(1-s)/2; S[i+n]=(1-t*s)/2);
 S~
};

\\ Check exact multiplicativity and vanishing on the dyadic parametrization
\\ for a full small residue field and for power-basis samples on both inputs.
localTests(f)={
 my(n=poldegree(f),L=if(n<=5,2^n,n+1),r=vector(L,i,if(n<=5,Pol(binary(i-1)),if(i==1,0,x^(i-2)))));
 for(i=1,L,
   my(t=r[i]^2);
   check(lam(f,1-2*t*(1+t),t)==vector(n)~,"elliptic class");
   check(lam(f,1+2*t*(1-t),-t,1)==vector(n)~,"second elliptic class");
   for(j=1,L,
     my(a=1+2*r[i],b=r[j],c=1+2*r[j],d=r[i]^2+r[j]);
     check((lam(f,a*c+2*b*d,a*d+b*c)-lam(f,a,b)-lam(f,c,d))%2==vector(n)~,"product")));
 print("local products ",L^2,", elliptic samples per sign ",L)
};

verify(n,seed,C,disc)={
 my(f=tri(n,seed),R=brackets(f),S=matrix(2*n,2*n),V=matrix(n,2*n),Z=matrix(n,2*n));
 check(polisirreducible(f*Mod(1,2)),"inertness");
 check(poldisc(f)==disc && disc%2 && issquarefree(disc),"discriminant");
 if(n==17,check(isprime(disc),"prime discriminant"));
 print("n = ",n,", f = ",f,", discriminant = ",disc);
 check(matsize(C)==[2*n,2*n] && denominator(C)==1,"coordinates");
 for(j=1,2*n,
   my(A=Polrev(C[1..n,j]),B=Polrev(C[n+1..2*n,j]));
   check(abs(polresultant(f,A^2-2*B^2))==1,"unit norm");
   S[,j]=unitSign(A,B,R); V[,j]=lam(f,A,B); Z[,j]=lam(f,A,B,1);
   check(V[,j]==byProducts(f,A,B,0) && Z[,j]==byProducts(f,A,B,1),"product cross-check"));
 S*=Mod(1,2);V*=Mod(1,2);
 check(matrank(S)==2*n,"signature rank");
 \\ The last n columns of S^-1 parametrize the units positive for +sqrt(2).
 my(W=(V*S^-1)[,n+1..2*n]);
 check(matrank(W)==n-1,"dyadic obstruction rank");
 check(W*vector(n,i,1)~==vector(n)~,"rational negative class");
 print("signature rank ",matrank(S),", restricted lambda rank ",matrank(W));
 print("columns by negative-sheet signs, ascending coefficient bits from LSB");
 print(vector(n,i,fromdigits(Vecrev(lift(W[,i])),2)));
 my(W1=(Z*S^-1)[,n+1..2*n],H=matker(matrix(1,n,i,j,Mod(1,2))));
 check(matrank(W*H)==n-1,"first relative rank");
 check(matrank(W1*H)==if(n==17,16,6),"second relative rank");
 print("even-sign ranks ",[matrank(W*H),matrank(W1*H)]);
 print("second map columns ",vector(n,i,fromdigits(Vecrev(lift(W1[,i])),2)));
 check(matrank(S[1..n,]+S[n+1..2*n,])==n,"signs of norms to K");
 localTests(f)
};
certify(n,seed)={
 my(b=bnfinit(tri(n,seed),1));
 check(b.no==1,"provisional class number");
 \\ A quotient of the trivial group is trivial. The preceding exact
 \\ signature check supplies all signs in K via norms. No regulator needed.
 check(bnfcertify(b,1)==1,"class number certification");
 print("n = ",n,", class number certified 1")
};
{
localTests(x^5+x^2+1);
verify(9,33,units9,232725718369);
verify(17,16,units17,1385944943839136125886906849);
certify(9,33);
certify(17,16);
print("All checks passed.")
}
