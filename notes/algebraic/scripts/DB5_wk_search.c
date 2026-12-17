/* Search for nonzero u in the trace-zero lattice of O_K (K totally real, degree n)
   with Tr u^3 = Tr u^5 = 0 and Tr(u^2) <= R^2.
   Fincke-Pohst enumeration; innermost coordinate by Horner on the cubic Tr((y0 + t e)^3).
   usage: wk_search file R workers worker_id */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#define MAXD 16
typedef long double ld;
int d, n; ld G[MAXD][MAXD], E[MAXD+1][MAXD], q[MAXD][MAXD];
long x[MAXD]; ld yp[MAXD+1][MAXD+1]; /* yp[i] = sum_{j>=i} x_j E[:,j] */
ld R2; long nodes=0, p3hits=0, sols=0; int W, wid; long cnt2=0;
ld e3[MAXD+1]; /* not used */
static void leaf(void){
  /* yp[1] holds contribution of x_1..x_{d-1}; solve over x_0 */
  ld *y0 = yp[1]; ld A=0,B=0,C=0,D=0;
  for(int k=0;k<n;k++){ ld a=y0[k], e=E[k][0]; A+=a*a*a; B+=3*a*a*e; C+=3*a*e*e; D+=e*e*e; }
  /* x_0 range from FP */
  ld c=0; for(int j=1;j<d;j++) c+=q[0][j]*x[j];
  ld rem = R2; for(int i=1;i<d;i++){ ld s=x[i]; for(int j=i+1;j<d;j++) s+=q[i][j]*x[j]; rem-=q[i][i]*s*s; }
  if(rem<0) return;
  ld r=sqrtl(rem/q[0][0]); long lo=(long)ceill(-c-r), hi=(long)floorl(-c+r);
  int allzero=1; for(int j=1;j<d;j++) if(x[j]) {allzero=0;break;}
  if(allzero && lo<1) lo=1;
  for(long t=lo;t<=hi;t++){
    nodes++;
    ld v=((D*t+C)*t+B)*t+A;
    if(fabsl(v)<0.5L){
      ld p3=0,p5=0,p2=0; for(int k=0;k<n;k++){ ld yy=y0[k]+t*E[k][0]; ld s2=yy*yy; p2+=s2; p3+=s2*yy; p5+=s2*s2*yy; }
      p3hits++;
      if(fabsl(p5)<0.5L){ sols++; printf("SOL p2=%.3Lf p3=%.2Le p5=%.2Le x=",p2,p3,p5); x[0]=t; for(int j=0;j<d;j++) printf("%ld ",x[j]); printf("\n"); fflush(stdout);}
    }
  }
}
static void rec(int i, ld rem){
  /* choose x_i, i>=1 */
  ld c=0; for(int j=i+1;j<d;j++) c+=q[i][j]*x[j];
  ld r=sqrtl(rem/q[i][i]); long lo=(long)ceill(-c-r), hi=(long)floorl(-c+r);
  int allzero=1; for(int j=i+1;j<d;j++) if(x[j]) {allzero=0;break;}
  if(allzero && lo<0) lo=0;
  for(long t=lo;t<=hi;t++){
    if(i==d-2){ if((cnt2++)%W!=wid) continue; }
    x[i]=t; ld s=t+c; ld nr=rem-q[i][i]*s*s; if(nr<0) continue;
    for(int k=0;k<n;k++) yp[i][k]=yp[i+1][k]+t*E[k][i];
    if(i==1) leaf(); else rec(i-1,nr);
  }
  x[i]=0;
}
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); ld R=strtold(argv[2],0); W=atoi(argv[3]); wid=atoi(argv[4]); R2=R*R;
  if(fscanf(f,"%d %d",&d,&n)!=2) return 1;
  for(int i=0;i<d;i++)for(int j=0;j<d;j++){ if(fscanf(f,"%Lf",&G[i][j])!=1) return 1; }
  for(int k=0;k<n;k++)for(int j=0;j<d;j++){ if(fscanf(f,"%Lf",&E[k][j])!=1) return 1; }
  /* FP decomposition: ||x||^2 = sum_i q_ii (x_i + sum_{j>i} q_ij x_j)^2 */
  ld a[MAXD][MAXD]; for(int i=0;i<d;i++)for(int j=0;j<d;j++) a[i][j]=G[i][j];
  for(int i=0;i<d;i++){ q[i][i]=a[i][i]; for(int j=i+1;j<d;j++) q[i][j]=a[i][j]/a[i][i];
    for(int k=i+1;k<d;k++) for(int l=k;l<d;l++) a[k][l]-=q[i][k]*q[i][l]*a[i][i];
    for(int k=i+1;k<d;k++) for(int l=k;l<d;l++) a[l][k]=a[k][l]; }
  for(int k=0;k<=n;k++) yp[d][k]=0;
  /* sanity: gram vs embeddings */
  ld err=0; for(int i=0;i<d;i++)for(int j=0;j<d;j++){ ld s=0; for(int k=0;k<n;k++) s+=E[k][i]*E[k][j]; err=fmaxl(err,fabsl(s-G[i][j])); }
  fprintf(stderr,"gram check err=%Le\n",err);
  /* top level is i=d-1, need the yp update there */
  rec(d-1,R2);
  fprintf(stderr,"done R=%Lf worker %d: inner=%ld p3hits=%ld sols=%ld\n",R,wid,nodes,p3hits,sols);
  return 0;
}
