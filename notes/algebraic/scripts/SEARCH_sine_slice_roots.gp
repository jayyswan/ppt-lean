\\ SEARCH_sine_slice_roots.gp
\\ Tries small rational settings (a,b) in the Engine S slice
\\     H = C_n(x) + a C_{n-1}(x) + b,   C_0=2, C_1=x, C_{j+1}=x C_j - C_{j-1},
\\ and lists the real roots it reaches. A root x in (-2,2) is read by ONE sine crossing:
\\     x = 2cos(theta),   cos(n theta) + a cos((n-1) theta) + b/2 = 0,
\\ cropped to the interval containing theta (Defs.lean Engine S; Audit-Sine-Settings §5.4).
\\ Certificates [exact]: irreducibility over Q; group contains A_n by Dedekind + Jordan
\\ (a Frobenius cycle type with a prime cycle p, n/2 < p < n-2, and no other cycle length
\\ divisible by p); S_n vs A_n by the discriminant square test.
\\ Usage:  gp -q SEARCH_sine_slice_roots.gp < /dev/null
\\         set NMIN,NMAX,HT below, or call run(nmin,nmax,ht[,target]).

C(j)=if(j==0,2,2*polchebyshev(j,1,x/2));

degs(P,q)=my(F=factormod(P,q)[,1]); vector(#F,k,poldegree(F[k]));

jordan2(P,n)={
  my(lc=pollead(P), d=poldisc(P));
  forprime(q=3,20000,
    if(lc%q==0 || d%q==0, next);
    my(L=degs(P,q));
    for(k=1,#L, my(p=L[k]);
      if(isprime(p) && 2*p>n && p<n-2,
        my(ok=1); for(m=1,#L, if(m!=k && L[m]%p==0, ok=0)); if(ok, return([q,p])))));
  0};

\\ small rationals of height <= ht
smallq(ht)={my(S=List()); for(den=1,ht, for(num=-ht,ht, if(gcd(num,den)==1, listput(S,num/den)))); vecsort(Vec(S),,8)};

found=List();

test(n,a,b)={
  my(H=C(n)+a*C(n-1)+b, P=H/content(H));
  if(!polisirreducible(P), return(0));
  my(J=jordan2(P,n)); if(J==0, return(0));
  my(grp=if(issquare(poldisc(P)),"A_n","S_n"));
  my(nr=polsturm(P), R, inside);
  R=select(r->abs(imag(r))<1e-20 && abs(real(r))<2, polroots(P));
  inside=vector(#R,k,real(R[k]));
  if(#inside==0, return(0));
  \\ crop interval for the first root: rational theta-interval containing no other crossing angle
  my(T=vecsort(vector(#inside,k,acos(inside[k]/2))), t0=acos(inside[1]/2), k0=0, lo, hi);
  for(k=1,#T, if(abs(T[k]-t0)<1e-30, k0=k));
  lo=if(k0>1, (T[k0-1]+t0)/2, t0/2); hi=if(k0<#T, (T[k0+1]+t0)/2, (t0+Pi)/2);
  lo=bestappr(lo,10^4); hi=bestappr(hi,10^4);
  listput(found,[n,a,b,grp,nr,J,P,inside,[lo,hi]]); 1};

run(nmin,nmax,ht,target=0)={
  my(Q=smallq(ht), cnt=0, tried=0);
  found=List();
  for(n=nmin,nmax, for(i=1,#Q, my(a=Q[i]); if(a==0,next);
     for(j=1,#Q, my(b=Q[j]);
        \\ x -> -x maps (a,b) to (-a,(-1)^n b), the same field: keep a>0 only
        if(a<0, next);
        tried++; cnt+=test(n,a,b))));
  print("# tried ",tried," settings, reached ",cnt," polynomials with group >= A_n and a root in (-2,2)");
  if(target!=0,
     my(hits=0); for(k=1,#found, my(F=found[k]);
        if(F[1]==poldegree(target) && F[5]==polsturm(target) && nfisisom(F[7],target)!=0,
           hits++; print("TARGET HIT: n=",F[1]," a=",F[2]," b=",F[3])));
     print("# target field hits: ",hits));
  found};

show(L,maxlines=40)={
  for(k=1,min(#L,maxlines), my(F=L[k], n=F[1]);
    printf("n=%d a=%s b=%s group %s (Jordan prime %d via p=%d), real roots %d, in (-2,2): %d\n",
      n,F[2],F[3],F[4],F[6][1],F[6][2],F[5],#F[8]);
    printf("   first root x = %.25g   theta = %.25g\n", F[8][1], acos(F[8][1]/2)))};

csv(L,file)={ system(Str("rm -f ",file));
  write(file,"degree_n,setting_a,setting_b,galois_group,number_of_real_roots,roots_in_(-2;2),root_x,angle_theta,crop_theta_from,crop_theta_to,sine_crossing_equation,integer_polynomial");
  for(k=1,#L, my(F=L[k], x0=F[8][1]);
    write(file, Str(F[1],",",F[2],",",F[3],",",F[4],",",F[5],",",#F[8],",",
      strprintf("%.30g",x0),",",strprintf("%.30g",acos(x0/2)),",",F[9][1],",",F[9][2],",",
      "cos(",F[1],"t) + (",F[2],")cos(",F[1]-1,"t) + (",F[3],")/2 = 0",",",F[7])))};

\\ Self-test of the target mode: a Tschirnhaus disguise of a found field must be detected.
selftest()={
  my(T=run(11,11,2), P=T[1][7], D=polredbest(subst(P,x,x+1)));
  my(r=run(11,11,2,D)); };

\\ default run (edit freely)
NMIN=11; NMAX=20; HT=4;
L=run(NMIN,NMAX,HT);
show(L,6);
csv(L,"sine_slice_roots.csv");
