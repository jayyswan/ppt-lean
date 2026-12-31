// Wall-Sign-Rank §§1–5. Independent small bases, no graph library.
// Work modulo a small prime, using ordinary integers below 2^53.
import assert from "node:assert/strict";
const range = n => Array.from({length:n},(_,i)=>i);
const mod = (v,p) => (v%p+p)%p;
function inv(a,p) {
  assert(mod(a,p));
  let s=1;
  for(let k=p-2;k;k>>=1,a=a*a%p) if(k&1)s=s*a%p;
  return mod(s,p);
}
function insert(A,row,p) {
  const b=row.slice();
  for(let j=0;j<b.length;j++) if(b[j]){
    if(!A[j]) {
      const s=inv(b[j],p);
      A[j]=b.map(v=>mod(v*s,p));
      return true;
    }
    const s=b[j];
    for(let i=j;i<b.length;i++)b[i]=mod(b[i]-s*A[j][i],p);
  }
  return false;
}
function rng(seed) {
  return n=>{seed=seed*48271%2147483647;return seed%n};
}
function graph(m) {
  if(m===4) return [[2,3,4,5],[0,1,4,5],[0,1,2,3],range(6)];
  const N=m+1, k=N<8?3:4, L=[],G=[];
  for(let i=0;i<N;i++){
    const T=[i,(i+1)%N,(i+k-1)%N];
    if(i===0||i===k)L.push(...T);
    else G.push([...T,N]);
  }
  return [...G,L];
}
function validate(G) {
  const n=G.length+2;
  assert.equal(G.flat().length,2*(n+G.length-1));
  assert(G.every(t=>new Set(t).size===t.length&&t.length%2===0&&t.length>=4));
  // Exhaust row subsets. For fixed rows the maximizing column subset
  // uses all columns contributing positive excess above two.
  for(let mask=1;mask<(1<<n)-1;mask++){
    const rows=range(n).filter(i=>mask>>i&1);
    if(rows.length<2)continue;
    const excess=G.reduce((s,t)=>s+Math.max(0,t.filter(i=>mask>>i&1).length-2),0);
    assert(excess<=2*rows.length-3);
  }
  // All rows and a proper column subset lose >=2 excess.
}
function point(m,p,draw,sign){
  const n=m+2;
  if(sign)return range(n).map(i=>range(m).map(l=>i===l?p-1:1));
  const roots=new Map(range(p-1).map(j=>[(j+1)**2%p,j+1]));
  const Y=Array.from(new Set(range(2*n).map(()=>draw(p)))).slice(0,n);
  assert.equal(Y.length,n);
  const z=range(p).filter(t=>Y.every(y=>roots.has((y+t)%p))).slice(0,m);
  assert.equal(z.length,m);
  const W=Y.map(y=>z.map(t=>mod(roots.get((y+t)%p)*(draw(2)?1:-1),p)));
  W.forEach((r,i)=>r.forEach((w,l)=>assert.equal(w*w%p,(Y[i]+z[l])%p)));
  return W;
}
function permutations(m){
  const out=[];
  function visit(x,s){
    if(x.length===m){out.push([x,s]);return}
    for(let j=0;j<m;j++)if(!x.includes(j))
      visit([...x,j],x.filter(v=>v>j).length%2?-s:s);
  }
  visit([],1);return out;
}
// Expand every determinant term. A selected edge in the complement
// contributes 1/w^2 to twice the logarithmic derivative of that term.
function gradient(G,W,p,perms) {
  const m=G.length,n=m+2;
  const terms=G.map(T=>range(m).map(l=>{
    const d=Array(n+m-1).fill(0);
    let u=1;
    for(let i=0;i<n;i++)if(!T.includes(i)){
      const w=W[i][l],s=inv(w*w%p,p);
      d[i]=s;if(l>0)d[n+l-1]+=s;
      u=u*w%p;
    }
    return {d,u};
  }));
  const v=Array(n+m-1).fill(0);
  let P=0;
  for(const [perm,sgn] of perms){
    let t=sgn;
    for(let a=0;a<m;a++)t=t*terms[a][perm[a]].u%p;
    P+=t;
    for(let a=0;a<m;a++){
      const D=terms[a][perm[a]].d;
      for(let j=0;j<v.length;j++)v[j]+=t*D[j];
    }
  }
  assert(perms.length*n*m*p*p<Number.MAX_SAFE_INTEGER);
  return [mod(P,p),v.map(a=>mod(a,p))];
}
function test(m,p,sign) {
  const G=graph(m), n=m+2, draw=rng(17482+n);
  validate(G);
  const W=point(m,p,draw,sign), A=[], perms=permutations(m);
  let rank=0, tries=0;
  while(rank<n+m-1&&tries++<180){
    const order=range(n);
    for(let i=n-1;i>0;i--){
      const j=draw(i+1);[order[i],order[j]]=[order[j],order[i]];
    }
    const [P,D]=gradient(G.map(t=>t.map(i=>order[i])),W,p,perms);
    if(P&&insert(A,D,p))rank++;
  }
  console.log({m,p,sign,rank,tries});
  assert.equal(rank,n+m-1);
}
for(const p of [10007,20011]){
  for(let d=2;d*d<=p;d++)assert(p%d);
  for(const m of [4,5,6])test(m,p,false);
  test(7,p,true);
}
// Control on the exceptional case. Omitting any ordinary row at m=6
// and leaving the hub unmarked forces column sums 2*3-6=0.
const bad=graph(6);
for(let i=0;i<7;i++)assert.equal(bad.reduce((s,t)=>s+(t.includes(i)?1:-1),0),0);
console.log("m=6 unmarked hub singular as predicted");
