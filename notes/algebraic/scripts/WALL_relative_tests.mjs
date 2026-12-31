// Exact small controls for the module and local-test proof in Wall-Relative-Tests.
import assert from 'node:assert/strict';

function rank(rows) {
  const basis = [];
  let r = 0;
  for (let x of rows) while (x) {
    const j = 31 - Math.clz32(x);
    if (!basis[j]) { basis[j]=x; r++; break; }
    x ^= basis[j];
  }
  return r;
}
function parity(v) {
  let bit=0;
  for (;v;v&=v-1) bit^=1;
  return bit;
}
function alternating(n, prefix=[], odd=0) {
  if (prefix.length===n) return odd ? [] : [prefix];
  const out=[];
  for (let i=0; i<n; i++) if (!prefix.includes(i)) {
    const inv = prefix.filter(x=>x>i).length;
    out.push(...alternating(n, [...prefix,i], odd^(inv&1)));
  }
  return out;
}
function perm(x,p) {
  return p.reduce((a,v,i)=>a|(((x>>i)&1)<<v),0);
}
const group=alternating(5);
assert.equal(group.length,60);
const V=Array.from({length:32},(_,i)=>i).filter(x=>!parity(x));
const maps=group.map(p=>V.map(x=>perm(x,p)));
let count=0;
for (let i=0;i<16;i++) for(let j=0;j<16;j++) for(let k=0;k<16;k++) {
  const orbit=maps.map(row=>row[i]|(row[j]<<5)|(row[k]<<10));
  assert.equal(rank(orbit),4*rank([V[i],V[j],V[k]]));
  count++;
}
// The constant row survives in the even-weight space in even degree.
assert.equal(rank(alternating(6).map(p=>perm(63,p))),1);
let tests=0;
for (let n=5;n<=15;n+=2) for (let r=0;r<=29;r++) {
  const t=Math.ceil(r/(n-1)), eq=[];
  for (let j=0;j<t;j++) {
    const bits=Array(n).fill(0);
    for (let i=0;i<n-1;i++) {
      const index=j*(n-1)+i;
      if (index<r) { bits[i]=1<<index; bits[n-1]^=bits[i]; }
    }
    assert.equal(bits.reduce((a,b)=>a^b),0);
    eq.push(...bits);
  }
  assert.equal(rank(eq),r);
  assert(t===0 || (t-1)*(n-1)<r);
  tests++;
}
console.log(count,"A5 orbits with multiplicity, all spans correct; A6 fixed-line control passed");
console.log(tests,"optimal test allocations passed");
