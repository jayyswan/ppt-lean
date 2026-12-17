/* W_K search, line version: enumerate x_1..x_{d-1} (projected norm <= R) by Fincke-Pohst;
   on each line u0 + t*b0 solve the cubic Tr((u0+t b0)^3)=0 for rational roots t=p/q with q | Tr(b0^3)
   (rational root theorem), then test Tr u^5 = 0 at the primitive integral vector q*u0 + p*b0.
   usage: wk_line file R workers worker_id */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#define MAXD 16
typedef long double ld;
int d,n; ld G[MAXD][MAXD],E[MAXD+1][MAXD],q[MAXD][MAXD];
long x[MAXD]; double yp[MAXD+1][MAXD+1]; double Ed[MAXD+1][MAXD]; ld R2; long lines=0,p3hits=0,sols=0; int W,wid; long cnt2=0;
long divs[64]; int ndiv=0;
static long gcdl(long a,long b){ if(a<0)a=-a; if(b<0)b=-b; while(b){long t=a%b;a=b;b=t;} return a; }
static int cubic_roots(ld Dl,ld Cl,ld Bl,ld Al,ld*r){ /* real roots of D t^3+C t^2+B t+A, double precision + 1 Newton step in ld */
  double D=Dl,C=Cl,B=Bl,A=Al; double rr[3]; int k;
  if(fabs(D)<0.5){ if(fabs(C)<0.5){ if(fabs(B)<0.5) return 0; rr[0]=-A/B; k=1;}
    else { double disc=B*B-4*C*A; if(disc<0) return 0; double s=sqrt(disc); double qq=-0.5*(B+(B>=0?s:-s));
      k=0; rr[k++]=qq/C; if(qq!=0) rr[k++]=A/qq; } }
  else { double a=C/D,b=B/D,c=A/D; double Q=(a*a-3*b)/9, Rr=(2*a*a*a-9*a*b+27*c)/54;
    if(Rr*Rr<Q*Q*Q){ double th=acos(Rr/sqrt(Q*Q*Q)); double m=-2*sqrt(Q);
      rr[0]=m*cos(th/3)-a/3; rr[1]=m*cos((th+2*M_PI)/3)-a/3; rr[2]=m*cos((th-2*M_PI)/3)-a/3; k=3; }
    else { double Aa=-copysign(cbrt(fabs(Rr)+sqrt(Rr*Rr-Q*Q*Q)),Rr); double Bb=(Aa!=0)?Q/Aa:0; rr[0]=(Aa+Bb)-a/3; k=1; } }
  for(int i=0;i<k;i++){ ld t=rr[i]; ld f=((Dl*t+Cl)*t+Bl)*t+Al, fp=(3*Dl*t+2*Cl)*t+Bl; r[i]=(fp!=0)?t-f/fp:t; }
  return k;
}
static void leaf(void){
  double *y0=yp[1]; double A=0,B=0,C=0,D=0;
  for(int k=0;k<n;k++){ double a=y0[k],e=Ed[k][0],a2=a*a; A+=a2*a; B+=a2*e; C+=a*e*e; D+=e*e*e; }
  B*=3; C*=3;
  lines++;
  ld r[3]; int k=cubic_roots(D,C,B,A,r);
  for(int i=0;i<k;i++) for(int s=0;s<ndiv;s++){
    long qd=divs[s]; ld rq=r[i]*qd; ld pr=roundl(rq); if(fabsl(rq-pr)>1e-4L*(1+fabsl(pr))) continue;
    long p=(long)pr;
    if(gcdl(qd,p)!=1) continue; /* t=p/qd in lowest terms, so handled by the smaller divisor */
    ld p2=0,p3=0,p5=0; for(int kk=0;kk<n;kk++){ ld yy=p*E[kk][0]; for(int j=1;j<d;j++) yy+=(ld)(qd*x[j])*E[kk][j]; ld s2=yy*yy; p2+=s2; p3+=s2*yy; p5+=s2*s2*yy; }
    if(fabsl(p3)>0.25L) continue;
    p3hits++;
    if(fabsl(p5)<0.25L){ sols++; printf("SOL p2=%.3Lf p3=%.2Le p5=%.2Le q=%ld x=",p2,p3,p5,qd); printf("%ld ",p); for(int j=1;j<d;j++) printf("%ld ",qd*x[j]); printf("\n"); fflush(stdout); }
  }
}
static void rec(int i,ld rem){
  ld c=0; for(int j=i+1;j<d;j++) c+=q[i][j]*x[j];
  ld r=sqrtl(rem/q[i][i]); long lo=(long)ceill(-c-r),hi=(long)floorl(-c+r);
  int allzero=1; for(int j=i+1;j<d;j++) if(x[j]){allzero=0;break;}
  if(allzero&&lo<0) lo=0;
  for(long t=lo;t<=hi;t++){
    if(i==d-2){ if((cnt2++)%W!=wid) continue; }
    x[i]=t; ld s=t+c; ld nr=rem-q[i][i]*s*s; if(nr<0) continue;
    for(int k=0;k<n;k++) yp[i][k]=yp[i+1][k]+t*Ed[k][i];
    if(i==1){ if(!(allzero&&t==0)) leaf(); } else rec(i-1,nr);
  }
  x[i]=0;
}
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); ld R=strtold(argv[2],0); W=atoi(argv[3]); wid=atoi(argv[4]); R2=R*R;
  if(fscanf(f,"%d %d",&d,&n)!=2) return 1;
  for(int i=0;i<d;i++)for(int j=0;j<d;j++) if(fscanf(f,"%Lf",&G[i][j])!=1) return 1;
  for(int k=0;k<n;k++)for(int j=0;j<d;j++) if(fscanf(f,"%Lf",&E[k][j])!=1) return 1;
  /* projected Gram for coordinates 1..d-1 orthogonal to b0: Fincke-Pohst on the full Gram, skipping level 0 */
  ld a[MAXD][MAXD]; for(int i=0;i<d;i++)for(int j=0;j<d;j++) a[i][j]=G[i][j];
  for(int i=0;i<d;i++){ q[i][i]=a[i][i]; for(int j=i+1;j<d;j++) q[i][j]=a[i][j]/a[i][i];
    for(int k=i+1;k<d;k++) for(int l=k;l<d;l++) a[k][l]-=q[i][k]*q[i][l]*a[i][i];
    for(int k=i+1;k<d;k++) for(int l=k;l<d;l++) a[l][k]=a[k][l]; }
  ld Dt=0; for(int k=0;k<n;k++) Dt+=E[k][0]*E[k][0]*E[k][0]; long Di=(long)roundl(Dt); if(Di<0)Di=-Di;
  if(Di==0) Di=1; for(long s=1;s<=Di;s++) if(Di%s==0 && ndiv<64) divs[ndiv++]=s;
  fprintf(stderr,"Tr(b0^3)=%ld, %d divisors\n",(long)roundl(Dt),ndiv);
  for(int k=0;k<=n;k++) yp[d][k]=0;
  for(int k=0;k<n;k++) for(int j=0;j<d;j++) Ed[k][j]=(double)E[k][j];
  rec(d-1,R2);
  fprintf(stderr,"done R=%Lf worker %d: lines=%ld p3hits=%ld sols=%ld\n",R,wid,lines,p3hits,sols);
  return 0;
}
