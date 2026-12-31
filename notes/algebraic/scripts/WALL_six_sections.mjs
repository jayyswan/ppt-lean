// Local collision and height controls for Wall-Six-Sections.
import assert from 'node:assert/strict';
function partitions(n, max=n) {
  if (!n) return [[]];
  let ans=[];
  for(let k=1;k<=Math.min(n,max);k++)
    for(const p of partitions(n-k,k)) ans.push([k,...p]);
  return ans;
}
// State at a point with k sections and zero or one vertical branch.
// Extremize future blowups and discrepancy costs over all contact trees
// with budget b of remaining pair intersection. Includes vertical nodes.
const cache=new Map();
function tree(k,vertical,b) {
  const key=[k,vertical,b].join('/');
  if(cache.has(key))return cache.get(key);
  if(k===1)return [vertical,0,0];
  const loss=k*(k-1)/2;
  if(b<loss) return null;
  const r=k+vertical, next=r%2, cost=Math.floor(r/2)-1;
  let best=[0,0,0];
  for(const parts of partitions(k)) {
    let dp=new Map([[0,[1+vertical*next,cost,cost*cost]]]);
    for(const h of parts) {
      const out=new Map();
      for(const [used,sum] of dp) for(let i=0;i<=b-loss-used;i++){
        const child=tree(h,next,i);
        if(!child)continue;
        const old=out.get(used+i)||[0,0,0];
        out.set(used+i,sum.map((x,j)=>Math.max(old[j],x+child[j])));
      }
      dp=out;
    }
    for(const row of dp.values()) best=best.map((x,j)=>Math.max(x,row[j]));
  }
  cache.set(key,best);
  return best;
}
let cases=0;
for(let k=1;k<=6;k++)for(const v of [0,1])for(let budget=0;budget<=48;budget++){
  const t=tree(k,v,budget);
  if(!t)continue;
  assert(t[0]<=8*budget+6*v && t[1]<=2*budget && t[2]<=4*budget);
  cases++;
}
function agrees(a,b) {
  return a.every((x,i)=> (x^b[i])===(a[0]^b[0]));
}
for(let k=2;k<=10;k++) {
  const pat=Array.from({length:k+1},(_,i)=>Array.from({length:k},(_,j)=>+(i===j)));
  const diff=pat.flatMap(a=>pat.filter(b=>a!==b&&agrees(a,b)));
  assert.equal(diff.length,k===2?2:0);
}
const N=864, coeff=3840+72*N*(N-1);
assert.equal(36*12*2,N);
for(const b of [0,1])for(const d of [0,1,10,100])for(const P of [0,15*d,30*d]){
  const H=90+coeff*d, l=2*P+3;
  // Clear denominator 72 of q instead of rounding if necessary.
  const q72=72*N*(N-1)*d+H;
  assert.equal(12*H*72,N*(q72-72*N*(N-1)*d));
  const lhs=72*(-8-8*P+H-2-2*P+2*b-2+6*l);
  const rhs=3*(72*(8+16*P-(2-2*b-3*l))+12*q72);
  assert(lhs>=rhs);
}
console.log("contact tree budgets",cases,"parity vectors 2..10, H=90+"+coeff+"d");
