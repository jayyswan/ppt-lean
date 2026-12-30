// Run with node notes/generalization/scripts/modular_values.mjs.
// Exact sign checks, followed by independent floating point controls.
import assert from "node:assert/strict";
for (const N of [2, 4, 11, 12, 15]) {
  const reps = new Map(), singles = new Set();
  const pm = (x,y) => Math.min((x%N)*N+y%N, ((N-x%N)%N)*N+(N-y%N)%N);
  let count=0;
  for (let a=0;a<N;a++) for (let b=0;b<N;b++)
  for (let c=0;c<N;c++) for (let d=0;d<N;d++) {
    if ((a*d-b*c+N*N)%N!==1) continue;
    count++;
    const pair = [pm(a,b),pm(c,d)].join("/");
    singles.add(pm(a,b));
    const id = Math.min(...[1,-1].map(s=>[a,b,c,d].reduce((t,u)=>N*t+(N+s*u)%N,0)));
    if (reps.has(pair)) assert.equal(reps.get(pair),id);
    reps.set(pair,id);
  }
  assert.equal(reps.size*(N===2?1:2),count);
  assert.ok(singles.size<reps.size);
  console.log("exact N, matrices, distinct singles, distinct pairs:",N,count,singles.size,reps.size);
}
const {PI,cos,sin,sqrt,exp,abs}=Math;
function close(a,b,tol) {
  assert.ok(abs(a-b)<tol,"expected "+a+" close to "+b+" within "+tol);
}
function delta(q) {
  let d=q;
  for(let m=1;m<=80;m++) d*=(1-q**m)**24;
  return d;
}
// Real/imaginary pairs. The second series is the first z derivative / (2*pi*i).
function theta(a,b,re,im,order) {
  let x=0,y=0;
  for(let n=-20;n<=20;n++){
    const u=n+a, r=u**order*exp(-PI*u*u*im), phi=PI*u*(u*re+2*b);
    x+=r*cos(phi);
    y+=r*sin(phi);
  }
  return [x,y];
}
function checkPhase([x,y],[u,v],r,phi) {
  close(x,r*(cos(phi)*u-sin(phi)*v),2e-13);
  close(y,r*(sin(phi)*u+cos(phi)*v),2e-13);
}
for(const [a,b] of [[1/11,1/4],[1/2,1/2],[1/3,1/7]]) {
  const t=1.37;
  for (const j of [0,1]) {
    checkPhase(theta(a,b,1,t,j),theta(a,b+a+0.5,0,t,j),1,-PI*a*(a+1));
    checkPhase(theta(a,b,0,1/t,j),theta(b,-a,0,t,j),sqrt(t)*t**j,2*PI*a*b+j*PI/2);
  }
}
console.log("numerical theta S and T phases passed, orders 0 and 1");
function complete(c) {
  // Composite midpoint integration of two smooth complete integrals.
  const n=8192, step=PI/(2*n);
  let K=0,E=0;
  for(let j=0;j<n;j++){
    const w=sqrt(1-c*sin(step*(j+.5))**2);
    K+=step/w;
    E+=step*w;
  }
  return [K,E];
}
for(const c of [0.3,0.5,0.73]) {
  const [K,E]=complete(c), q=exp(-2*PI*complete(1-c)[0]/K), h=(K/PI)**2;
  const D=delta(q), E4=16*h*h*(1-c+c*c), E2=4*K*(3*E-(2-c)*K)/PI**2;
  close(16*h**6*c*c*(1-c)**2/D,1,2e-12);
  const [x,y,z]=[2-c,-1-c,2*c-1].map(t=>h*t/3);
  const vals=[delta(q*q),delta(sqrt(q))/4096,delta(-sqrt(q))/4096];
  const trace=j=>[x,y,z].reduce((s,t,i)=>s+t**j*vals[i],0);
  const expected=[-3/256,0,E4/12288];
  expected.forEach((t,j)=>close(trace(j)/D,t,2e-13));
  const recovered=D*(expected[2]+y*z*expected[0])/((x-y)*(x-z));
  close(recovered/vals[0],1,2e-10);
  if(c===0.5) assert.equal(z,0);
  // X at 1/N from (2). Verify the real point has order N by checking
  // x([(N-1)/2]Q)=x([(N+1)/2]Q), avoiding a final near-vertical sum.
  for(const N of [11,13]){
    let L=0;
    for(let m=1;m<=80;m++) L+=m*q**m*cos(2*PI*m/N)/(1-q**m);
    const X=1/(4*sin(PI/N)**2)-E2/12-2*L;
    const Y=sqrt((X-x)*(X-y)*(X-z));
    const A=x*y+y*z+x*z;
    let u=X,v=Y;
    for(let j=1;j<=(N-1)/2;j++){
      const slope=j===1?(3*X*X+A)/(2*Y):(v-Y)/(u-X);
      const next=slope*slope-X-u;
      if(j===(N-1)/2) close(next,u,5e-10);
      v=slope*(X-next)-Y;
      u=next;
    }
  }
  console.log("numerical c, relative trace recovery error, 11 and 13 group checks passed:",c,abs(recovered/vals[0]-1));
}
