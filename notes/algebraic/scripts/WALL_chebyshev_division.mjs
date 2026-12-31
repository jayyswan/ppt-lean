// Exact controls for Wall-Chebyshev-Division. No point search.
import assert from "node:assert/strict";
const range=n=>Array.from({length:n},(_,i)=>i);
function C(d,x) {
  for(;d>1;d/=2)x=x*x-2n;
  return x;
}
function mul(f,g) {
  const r=Array(f.length+g.length-1).fill(0n);
  f.forEach((x,i)=>g.forEach((y,j)=>{r[i+j]+=x*y}));
  return r;
}
function cheb(d,f) {
  for(;d>1;d/=2){f=mul(f,f);f[0]-=2n}
  return f;
}
// Verify C_d(t+1/t) = t^d+t^-d in homogeneous coordinates.
function lift(d){
  let P=[1n,0n,1n];
  for(let e=2;e<=d;e*=2){P=mul(P,P);P[e]-=2n}
  assert.deepEqual(P,range(2*d+1).map(i=>i===0||i===2*d?1n:0n));
}
function stab(d) {
  const odd=range(d).map(i=>2*i+1);
  return odd.filter(h=>odd.every(k=>(k<d)===((h*k%(2*d))<d)));
}
let nCurves=0,nMaps=0;
for(let d=4;d<=1024;d*=2) {
  const odd=range(d).map(i=>2*i+1);
  const rep=k=>Math.min(k,(3*d-k)%(2*d));
  assert.deepEqual(stab(d),[1,d-1]);
  assert.equal(new Set(odd.map(rep)).size,d/2);
  const pos=odd.filter(k=>k<d/2), both=[...pos,...pos.map(k=>2*d-k)];
  assert.equal(pos.length,d/4);
  assert.equal(new Set(both.map(rep)).size,d/2);
  // Eigenspaces invariant under inversion and (-t,-w).
  for(let k=1;k<d;k++) {
    const r=(d-k);
    if(k%2) {
      assert(k!==r);
      assert.equal(rep(k),rep(r));
      assert.equal(k*(d-1)%(2*d),r);
    }
  }
  assert.equal(C(d/2,-2n),2n);
  if(d<=128) {
    lift(d);
    for(let m=d;m<=128;m*=2){
      const x=cheb(m/d,[0n,1n]),u=mul(x,x),q=u.slice();q[0]-=2n;
      const rhs=mul(u,cheb(d/2,q));
      assert.deepEqual(rhs,mul(u,cheb(m,[0n,1n])));
      nMaps++;
    }
  }
  nCurves++;
}
// A non-power of two invalidates the unit-orbit argument.
assert(9*3%24===3);
assert.equal(new Set(range(12).map(i=>3*(2*i+1)%24)).size,4);
console.log(nCurves,"layers, CM embedding counts and half stabilizers verified");
console.log(nMaps,"projection identities and Laurent lift through 128 verified");
console.log("d=12 control: multiplier 3 collapses the odd residues to four classes");
