// Wall-Common-Shifts §§0–3. Local proof controls, no number-field search.
import assert from "node:assert/strict";
const range=n=>Array.from({length:n},(_,i)=>i);
const sum=L=>L.reduce((a,b)=>a+b,0);
const even=x=>x%2===0;
// Entries are valuations of a-z_j in normalized local units of valuation.
// Compute h and norm(h) first, then test d_j in each local factor.
function relative(rows,e,f) {
  return rows[0].every((_,j)=>{
    const h=rows.map(r=>r[j]-r[0]);
    const norm=sum(h.map((x,i)=>x*f[i]));
    return h.every((x,i)=>even(x-e[i]*norm));
  });
}
function criterion(rows,e) {
  const odd=rows.map(r=>!even(sum(r)));
  if(!odd.some(Boolean))return true;
  if(!odd.every((b,i)=>b===!even(e[i])))return false;
  return rows[0].some((_,j)=>rows.every((r,i)=>!odd[i]||!even(r[j])));
}
let checks=0;
for(const [e,f] of [
  [[1,1,1,1,1],[1,1,1,1,1]],
  [[1,1,1,2],[1,1,1,1]],
  [[1,1,3],[1,3,1]],
  [[1,2,1],[2,2,1]],
  [[3,2,1],[1,1,2]]
]){
  assert(!even(sum(e.map((a,i)=>a*f[i]))));
  const m=6, ways=[Array(m).fill(-1),Array(m).fill(0)];
  for(const j of range(m))for(const v of [1,2])
    ways.push(range(m).map(l=>l===j?v:0));
  function visit(rows){
    if(rows.length<e.length){
      for(const row of ways)visit([...rows,row]);
      return;
    }
    assert.equal(relative(rows,e,f),criterion(rows,e));
    if(relative(rows,e,f))
      assert.equal(!even(sum(rows.map((r,i)=>sum(r)*f[i]))),rows.some(r=>!even(sum(r))));
    checks++;
  }
  visit([]);
}
console.log(checks,"weighted local arrays passed");
const labels=[0,1,2,3],ones=Array(5).fill(1);
const G=(c,D)=>labels.reduce((a,j)=>a*(c-j*D),1);
function val(x){
  assert(x!==0);
  let v=0;while(x%5===0){v++;x/=5}return v;
}
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
// In Z_5^5 use the basis 1,e_2,...,e_5.
function split(A,D,expect){
  const c=A[0], b=A.slice(1).map(x=>x-c);
  const t=b.reduce(gcd,G(c,D));
  const H=A.map(x=>val(G(x,D)));
  const rows=A.map(x=>labels.map(j=>val(x-j*D)-val(D)));
  assert.equal(relative(rows,ones,ones),expect);
  assert.equal(H.every(v=>even(v-val(t))),expect);
  console.log("orders",H,"gcd order",val(t),"passes",expect);
  return H;
}
split([5,10,15,20,30],1,true);
const mixed=split([5,6,7,8,10],1,false);
assert(mixed.every(v=>even(v-Math.min(...mixed))));
split([5,10,15,20,25],1,false);
split([25,1,2,3,4],5,false);
split([125,1,2,3,4],5,true);
// Q_5^3 x Q_5(sqrt(5)). At the ramified factor a=6 meets
// a different shift to order two. No common label is needed there.
const rows=[5,5,5,6].map((x,i)=>labels.map(j=>val(x-j)*(i===3?2:1)));
assert(relative(rows,[1,1,1,2],[1,1,1,1]));
assert(!relative(rows,[1,1,1,1],[1,1,1,1]));
// Verify the conic identity over Z[B,x] by bidegree interpolation.
// delta=B^2-2. Clearing denominators gives bidegree at most (6,4).
for(const B of range(7).map(BigInt))for(const x of range(5).map(BigInt)) {
  const d=B*B-2n,t=1n+d*x*x;
  const U=B*t+2n*d*x,V=t+2n*B*x,D=1n-d*x*x;
  assert.equal(U*U-2n*D*D,d*V*V);
  assert.equal(U-B*D,2n*d*x*(1n+B*x));
}
console.log("ramified label and conic identity passed");
