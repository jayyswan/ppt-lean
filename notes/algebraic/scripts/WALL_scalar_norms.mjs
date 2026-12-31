// Exact controls of Wall-Scalar-Norms. No field or generator search.
import assert from "node:assert/strict";
const range=n=>Array.from({length:n},(_,i)=>i);
function det(M) {
  const a=M.map(r=>r.slice());
  let last=1n, sign=1n;
  for(let i=0;i<a.length-1;i++) {
    let k=i;
    while(k<a.length && !a[k][i]) k++;
    if(k===a.length)return 0n;
    if(k!==i) { [a[i],a[k]]=[a[k],a[i]]; sign=-sign; }
    for(let j=i+1;j<a.length;j++)for(let l=i+1;l<a.length;l++) {
      const y=a[i][i]*a[j][l]-a[j][i]*a[i][l];
      assert.equal(y%last,0n);
      a[j][l]=y/last;
    }
    last=a[i][i];
  }
  return sign*a.at(-1).at(-1);
}
function mul(a,b) {
  const c=Array(a.length+b.length-1).fill(0n);
  a.forEach((x,i)=>b.forEach((y,j)=>{c[i+j]+=x*y}));
  return c;
}
function disc(f) {
  const n=f.length-1, d=f.slice(1).map((a,i)=>a*BigInt(i+1));
  const rows=(h,k)=>range(k).map(i=>range(2*n-1).map(j=>h[j-i]??0n));
  const D=det([...rows(f,n-1),...rows(d,n)]);
  assert(D%f[n]===0n);
  return (n%4>=2?-1n:1n)*D/f[n];
}
const value=(f,x)=>f.reduceRight((y,c)=>y*x+c,0n);
function valuation(x,p) {
  assert(x!==0n);
  let v=0;
  while(x%p===0n){v++; x/=p;}
  return v;
}
let C=[0n,1n];
for(const m of [2,4,8,16,32]) {
  C=mul(C,C); C[0]-=2n;
  assert.equal(disc(C),2n**BigInt(m-1)*BigInt(m)**BigInt(m));
}
console.log("Chebyshev discriminants through 32 verified");
const shifts=[0n,1n,2n,3n];
const factors=shifts.map(j=>[1n,-3n*j,3n*j*j,2n-j**3n]);
const H=factors.reduce(mul), D=disc(H);
assert(D!==0n && H[12]!==0n);
assert.equal(H[0],1n);
const slots=(c,d)=>shifts.map(j=>(d-c*j)**3n+2n*c**3n);
const product=l=>l.reduce((a,b)=>a*b,1n);
for(const c of [-2n,1n,7n])for(const d of [1n,4n,19n]){
  const v=slots(c,d);
  assert.equal(product(v),H.reduce((s,x,i)=>s+x*c**BigInt(i)*d**BigInt(12-i),0n));
  for(const j of shifts) {
    const a=d-c*j;
    assert.equal(det([[a,0n,2n*c],[c,a,0n],[0n,c,a]]),v[Number(j)]);
  }
}
console.log("degree",H.length-1,"leading",String(H[12]),"discriminant",String(D));
// Deterministic Hensel lift at a good linear root. Compare valuations in each factor.
const p=41n;
assert((D*H[12])%p!==0n);
const root=range(Number(p)).map(BigInt).find(j=>value(factors[0],j)%p===0n);
assert(root!==undefined);
const lift=range(Number(p)).map(i=>root+BigInt(i)*p).find(x=>value(H,x)%(p*p)===0n);
assert(lift!==undefined);
const withOrder=(x,h,v)=>[x,x+h].find(y=>valuation(value(H,y),p)===v);
for(const [x,ord] of [[withOrder(root,p,1),1],[withOrder(lift,p*p,2),2]]) {
  assert.deepEqual(slots(x,1n).map(t=>valuation(t,p)),[ord,0,0,0]);
  console.log("good prime",String(p),"argument",String(x),"valuation",ord);
}
assert.equal(valuation(product(slots(1n,p)),p),0);
assert.equal(valuation(product(slots(p,1n)),p),0);
// A rational square can hide two odd slots at distinct residue roots.
// b^3-4b^2+3b+c, shifts 0,1. The monic cubic has no rational root.
for(const c of [5n,25n]){
  const f=[c,3n,-4n,1n];
  for(const i of [1n,5n,25n])assert(value(f,i)!==0n && value(f,-i)!==0n);
  assert(disc(f)%5n!==0n);
  const v=[0n,1n].map(z=>value(f,z));
  assert.equal(product(v),c*c);
  assert.equal(valuation(product(v),5n),2*valuation(c,5n));
  assert.deepEqual(v.map(t=>valuation(t,5n)),c===5n?[1,1]:[2,2]);
  console.log("collision determinant",String(c*c),"valuations",v.map(t=>valuation(t,5n)));
}
