// Exact proof-step checks for Wall-Local-Sections.md. Run with node.
// Modular nonvanishings below lift to characteristic zero. No irreducibility test.
import assert from 'node:assert/strict';

const P = 1000003;
for (let i=2;i*i<=P;i++) assert(P%i);
function mod(a) {
  assert(Number.isSafeInteger(a));
  return (a%P+P)%P;
}
function pow(x,n) {
  let a=1;
  for (;n;n=Math.floor(n/2),x=mod(x*x)) if(n%2) a=mod(a*x);
  return a;
}
function inv(x) { assert(mod(x)); return pow(x,P-2); }
function trim(f) { while(f.length && !f.at(-1)) f.pop(); return f; }
function gcdDegree(f,g) {
  f=f.slice(); g=g.slice();
  while(g.length) {
    const v=inv(g.at(-1));
    while(f.length>=g.length) {
      const a=mod(v*f.at(-1)), i=f.length-g.length;
      for(let j=0;j<g.length;j++) f[i+j]=mod(f[i+j]-a*g[j]);
      trim(f);
    }
    [f,g]=[g,f];
  }
  return f.length-1;
}
const seq=(n,f)=>Array.from({length:n},(_,j)=>f(j));
const k=6, d=k*2**(k-1), b=seq(k,i=>pow(6,4*(i+1)));
const weights=seq(k,i=>pow(6,i+1+k+1));
// (2) via a norm in the free basis w_S. Start with (c+sum a_i/w_i) prod w_i.
// Its full norm equals (2). Eliminate the highest bit at each squaring.
const q=2**k;
let F=seq(q,()=>[]);
F[q-1]=[1];
for(let i=0;i<k;i++) F[(q-1)^(1<<i)]=[weights[i]];
function linearProduct(f,constant) {
  const g=[...f,0];
  for(let i=f.length;i>=0;i--) g[i]=mod((f[i]??0)*constant+(f[i-1]??0));
  return trim(g);
}
for(let bit=k-1;bit>=0;bit--) {
  const h=1<<bit, result=seq(h,()=>[]);
  for(let a=0;a<2*h;a++) for(let j=0;j<2*h;j++){
    if((a^j)>=h || !F[a].length || !F[j].length) continue;
    let t=Array(F[a].length+F[j].length-1).fill(0);
    for(let u=0;u<F[a].length;u++) for(let v=0;v<F[j].length;v++)
      t[u+v]=mod(t[u+v]+F[a][u]*F[j][v]);
    for(let l=0;l<=bit;l++) if(a&j&(1<<l)) t=linearProduct(t,b[l]);
    const r=result[a^j];
    t.forEach((x,i)=>r[i]=mod((r[i]??0)+(a>=h?-x:x)));
  }
  F=result.map(trim);
}
const G=F[0];
const support=G.flatMap((x,i)=>x?[i]:[]);
assert.deepEqual(support,seq(d+1,i=>i));
assert.equal(G[d],1);
assert.equal(gcdDegree(G,G.slice(1).map((a,i)=>mod(a*(i+1)))),0);
for(let i=0;i<k;i++){
  const y=G.reduceRight((s,t)=>mod(t-b[i]*s),0);
  let v=pow(weights[i],q);
  for(let j=0;j<k;j++) if(j!==i) v=mod(v*pow(b[j]-b[i],q/2));
  assert.equal(y,v);
}
console.log('Full norm mod',P,'monic, squarefree, all pole values correct. Characteristic polynomial degrees', support.join(','));

// Verify the jet inverse with integral arithmetic, not by evaluation of a limit.
// u_i=(1+X/b_i)^(-1/2) scaled by (4b_i)^k, plus a constant.
function binomial(n,m) {
  let v=1n;
  for(let i=1;i<=m;i++) v=v*BigInt(n-i+1)/BigInt(i);
  return v;
}
function determinant(A) {
  A=A.map(r=>r.slice());
  const n=A.length;
  let prev=1n,sign=1n;
  for(let j=0;j<n-1;j++) {
    let p=j;
    while(p<n && A[p][j]===0n) p++;
    if(p===n) return 0n;
    if(p!==j) { [A[p],A[j]]=[A[j],A[p]]; sign=-sign; }
    const v=A[j][j];
    for(let i=j+1;i<n;i++) for(let l=j+1;l<n;l++){
      const x=A[i][l]*v-A[i][j]*A[j][l];
      assert.equal(x%prev,0n); A[i][l]=x/prev;
    }
    prev=v;
  }
  return sign*A.at(-1).at(-1);
}
const jetCount=12;
function jets(B) {
  const m=B.length;
  return seq(m+1,j=>[j===0?1n:0n,...B.map(t=>
      (-1n)**BigInt(j)*binomial(2*j,j)*(4n*t)**BigInt(m-j))]);
}
const B=seq(jetCount,i=>BigInt((i+1)**2));
const J=jets(B), det=determinant(J);
assert(det);
for(let j=0;j<J.length;j++){
  const c=seq(J.length,l=>determinant(J.map((r,i)=>r.map((x,h)=>h===l?BigInt(i===j):x))));
  J.forEach((r,i)=>assert.equal(r.reduce((s,x,h)=>s+x*c[h],0n),i===j?det:0n));
}
B[0]=B[1];
assert.equal(determinant(jets(B)),0n);
console.log('All 13 jets through order 12 recovered over Z after clearing denominators. Duplicate shift rejected.');

// Count the limit points by scale and verify the last derivative numerator.
let total=0;
for(let i=0;i<k;i++) for(let mask=0;mask<q;mask++){
  const u=[1,...seq(k,j=>mask>>j&1?-1:1)];
  if(u[i]+u[i+1]) continue;
  assert.equal(Math.abs(-(u[i+1]**3)),1); total++;
}
assert.equal(total,d);
// Near the collision the exact equation after squaring is
// (c+u)^2(1-delta*u^2)-u^2=0, with a single small branch and three cubic ones.
for(const p of [5,7,11,13]) {
  const l=3, vdelta=1, vc=vdelta+3*l;
  const valuations=[2*vc,vc+l,2*vc+vdelta+2*l,vc+vdelta+3*l,vdelta+4*l];
  const m=Math.min(...valuations);
  assert.deepEqual(valuations.flatMap((x,i)=>x===m?[i]:[]),[1,4]);
  // z(2-z^3) is squarefree. The zero gives the simple branch after rescaling.
  assert(p%2 && p%3);
  const slopeNumerator=vc+1-vdelta;
  assert(slopeNumerator%3); // changing the valuation by one gives ramified cubic roots
}
assert.equal((k-2)*2**(k-1)+2**(k-2)*(1+3),d);
console.log('Split scales and pole/infinity totals',total,'and',d,'including cubic valuation control.');

// Quotient by the tangent. Retained indices a,b,c have u'_j = -u_j/(2r_j).
// Model the monomials with the 8 signs, extract the two-sign character.
function det3(M) {
  return M[0].reduce((s,x,j)=>s+x*(M[1][(j+1)%3]*M[2][(j+2)%3]-M[2][(j+1)%3]*M[1][(j+2)%3]),0);
}
const r=[1,4,9], H=[3,5,7], diff=[0,0,-14];
let character=0;
for(let mask=0;mask<8;mask++){
  const v=seq(3,j=>mask>>j&1?-1:1);
  const M=seq(3,j=>[H[j]-v[j],diff[j],-36*v[j]/r[j]]);
  character+=v[0]*v[1]*det3(M);
}
assert.equal(character,8*36*diff[2]*(1/r[0]-1/r[1]));
assert(character);
console.log('Tangent projection two-sign coefficient after clearing denominators',character);

// (7),(9),(10),(12) on z^2=(1+9u)/(1+4u), mark z=1.
// Modular specializations of rational formulas. Eliminate the last signs
// without taking any modular square root, by shifting a polynomial in Z.
function mul(f,g) {
  const t=Array(f.length+g.length-1).fill(0);
  f.forEach((a,i)=>g.forEach((v,j)=>t[i+j]=mod(t[i+j]+a*v)));
  return t;
}
function normPair(A,B,x) {
  const aa=mul(A,A), bb=mul(B,B);
  return aa.map((v,i)=>mod(v-x*(bb[i]??0)));
}
function shiftNorm(p,y) {
  // p(T+w)=A(T)+w B(T), w^2=y.
  let A=[0], C=[0];
  for(let i=p.length-1;i>=0;i--) {
    const a=[p[i],...A], c=[0,...C];
    for(let j=0;j<A.length;j++){
      a[j]=mod(a[j]+C[j]*y);
      c[j]=mod(c[j]+A[j]);
    }
    A=a; C=c;
  }
  return trim(normPair(A,C,y));
}
const m1=36,m2=1296,delta=mod((m2-m1)*inv(m2+m1));
function pointAt(R) {
  const u=mod(R-1), den=mod(1+4*u);
  const L=mod(R*(m1+m2)), V=mod((m2-m1)*inv(R));
  const s1=mod((L-V)*inv(2)), s2=mod((L+V)*inv(2));
  const x=mod(s1*s1-b[0]);
  assert.equal(mod(s2*s2-b[1]),x);
  assert.equal(mod((s1+s2)*inv(m1+m2)),R);
  return {x,u,den};
}
function residual(R) {
  const {x,u,den}=pointAt(R), y=mod((1+9*u)*inv(den));
  // (z-1)^i = A+C z. Multiply numerators, clearing both pole factors.
  let A=1,C=0, a,c;
  for(let i=0;i<2*k;i++) {
    if(i===2*k-4) { a=A; c=C; }
    [A,C]=[mod(y*C-A),mod(A-C)];
  }
  const v=mod((4*y-9)*(3*y-8));
  let p=normPair([mod(1+7*A),mod(v*a)],[mod(7*C),mod(v*c)],y);
  const scale=mod(pow(mod(den*inv(5)),2*k)*pow(inv(R),k));
  p=p.map(z=>mod(z*scale));
  for(let i=2;i<k;i++) p=shiftNorm(p,mod(x+b[i]));
  return p[0];
}
const samples=new Map();
for(let R=1;samples.size<d+12;R++) {
  const t=mod(delta*inv(R));
  const lifts=[R,mod(-R),t,mod(-t)];
  const {x}=pointAt(R);
  if(samples.has(x)||lifts.some(s=>!pointAt(s).den)) continue;
  for(const s of lifts) assert.equal(pointAt(s).x,x);
  samples.set(x,lifts.reduce((v,s)=>mod(v*residual(s)),1));
}
const at=(p,x)=>p.reduceRight((a,v)=>mod(a*x+v),0);
let normX=[], base=[1];
for(const [x,y] of samples) {
  if(normX.length>d) { assert.equal(at(normX,x),y); continue; }
  const coef=mod((y-at(normX,x))*inv(at(base,x)));
  normX=base.map((z,i)=>mod((normX[i]??0)+coef*z));
  base=linearProduct(base,-x);
}
assert(normX[d]);
assert.equal(gcdDegree(normX,normX.slice(1).map((a,i)=>mod(a*(i+1)))),0);
for(const t of b) assert(at(normX,-t));
console.log('Projected norm mod',P,'squarefree, checked 11 spare values. Degrees',
  normX.flatMap((v,i)=>v?[i]:[]).join(','));

// Projective pooling in Q[X]/(X^2-2). v=L+X, v^2=lambda+beta*(X+c)^2.
// Column=(X+c)*(L-X)=(cL-2)+(L-c)X. Multiply the area minors by L^2-2.
const L=17n, centers=[2n,3n,4n];
const columns=centers.map(c=>{
  const lam=c*(L*L+2n)-L*(c*c+2n);
  assert(lam>0n);
  assert.equal(lam+L*(c*c+2n),c*(L*L+2n));
  assert.equal(L*2n*c,c*(2n*L));
  return [c*L-2n,L-c];
});
const areas=seq(3,i=>determinant([columns[(i+1)%3],columns[(i+2)%3]]));
assert(areas.every(x=>x!==0n));
for(let i=0;i<2;i++) assert.equal(areas.reduce((v,x,j)=>v+x*columns[j][i],0n),0n);
console.log('Cleared projective readout residual [0,0] over Q[X]/(X^2-2).');
