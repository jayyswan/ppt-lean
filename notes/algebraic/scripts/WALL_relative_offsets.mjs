/* Exact proof controls for Wall-Relative-Offsets and Wall-Cyclic-Rank.
   Run with node. All large integer arithmetic uses BigInt. */
import assert from "node:assert/strict";

const range = n => Array.from({length:n}, (_,i)=>i);
const zero = [0n,0n,0n,0n], unit = [1n,0n,0n,0n];
const scale = (x,c) => x.map(t=>t*BigInt(c));
const val = n => scale(unit,n);
const add = (...a) => a.reduce((x,y)=>x.map((v,i)=>v+y[i]),zero);
const sub = (x,y) => add(x,scale(y,-1));
function mult(x,y) {
  let z=zero.slice();
  for(let i=0;i<4;i++) for(let j=0;j<4;j++)
    z[i^j]+=x[i]*y[j]*[1n,13n,73n,949n][i&j];
  return z;
}
const prod = (...a) => a.reduce(mult,unit);
const sq = x => mult(x,x), cube = x => mult(x,sq(x));
const nonzero = x => x.some(v=>v!==0n);
const conjugate = (a,i) => a.map((v,j)=>[1n,-1n,-1n,1n][i&j]*v);
function det(columns) {
  if(columns.length===1) return columns[0][0];
  return add(...columns.map((v,i)=>scale(mult(v[0],det(columns.filter(
    (_,j)=>j!==i).map(c=>c.slice(1)))),i%2?-1:1)));
}
function kmul(x,y) { // X^3=2 over the biquadratic field
  const v=[zero,zero,zero];
  x.forEach((a,i)=>y.forEach((b,j)=>{
    v[(i+j)%3]=add(v[(i+j)%3],scale(mult(a,b),i+j>=3?2:1));
  }));
  return v;
}
function reverse([a,b,c]) {
  return [sub(sq(a),scale(mult(b,c),2)),sub(scale(sq(c),2),mult(a,b)),
    sub(sq(b),mult(a,c))];
}
const plus = (a,b) => range(Math.max(a.length,b.length)).map(
  i=>add(a[i]||zero,b[i]||zero));
const times = (a,b) => {
  const r=Array(a.length+b.length-1).fill(zero);
  a.forEach((x,i)=>b.forEach((y,j)=>{r[i+j]=add(r[i+j],mult(x,y))}));
  return r;
};
const support = a => a.flatMap((x,i)=>nonzero(x)?[i]:[]);
function remainder(a,b) { // pseudo-division
  a=a.slice();
  for(let i=a.length-b.length;i>=0;i--) {
    const c=a.at(-1);
    a=a.map(x=>mult(x,b.at(-1)));
    b.forEach((x,j)=>a[i+j]=sub(a[i+j],mult(c,x)));
    assert(!nonzero(a.pop()));
  }
  return a;
}
function endpoint() {
  for(const p of [13,73]) {
    assert(p%4===1 && p%5===3 && p%8=== (p===13?5:1));
    for(let i=2;i*i<=p;i++) assert(p%i!==0);
    assert(range(p).every(i=>i**3%p!==2)); // inert in X^3-2
  }
  // b/120 is a unit at every place over 2 and 5. At 3 we need only integrality.
  const b0=[0n,1n,2n,0n], I=range(4);
  const norm=prod(...I.map(i=>conjugate(b0,i)));
  assert.deepEqual(norm,val((13-4*73)**2));
  for(const p of [2n,5n]) assert(norm[0]%p!==0n);
  // 3<sqrt(13)<4, 8<sqrt(73)<9. 1<X<4/3.
  assert(3**2<13 && 4**2>13 && 8**2<73 && 9**2>73 && 4**3>2*3**3);
  const low=120*(2*8-4);
  assert(low>1000 && 100n*(8n*BigInt(low)**3n+16n)<BigInt(low)**4n-16n*BigInt(low));
  const rows=I.map(i=>{
    const b=scale(conjugate(b0,i),120), r=sub(val(2),cube(b));
    const half=sq(b).map(t=>{assert(t%2n===0n);return t/2n;});
    const n=add(sq(half),scale(b,4));
    const W=[val(2),scale(half,-1),b];
    assert.deepEqual(kmul(W,W),[scale(r,2),zero,n]);
    const adj=reverse(W), [d,e,f]=kmul(W,adj);
    assert(nonzero(d) && !nonzero(e) && !nonzero(f));
    // z=-2r/n, M(X)=(X-1)/(2-X), -M(z)=N/D
    const D=scale(add(n,r),2), N=add(n,scale(r,2));
    assert(nonzero(N)&&nonzero(D));
    return {r,n,W,adj,d,D,N};
  });
  for(let i=0;i<4;i++) for(let j=0;j<i;j++) {
    const a=rows[i], b=rows[j];
    assert(nonzero(sub(mult(a.N,b.D),mult(b.N,a.D))));
  }
  const cof=I.map(i=>scale(det(rows.filter((_,j)=>i!==j).map(t=>t.adj)),i%2?-1:1));
  assert(cof.every(nonzero));
  for(let k=0;k<3;k++) assert(!nonzero(add(...I.map(i=>mult(cof[i],rows[i].adj[k])))));
  const weights=I.map(i=>mult(cof[i],rows[i].d)); // sum weights/W_i=0
  // Squared terms after clearing a common product in T=s^2
  const E=I.map(i=>rows.filter((_,j)=>i!==j).reduce(
    (p,{N,D})=>times(p,[N,D]),[sq(weights[i])]));
  let C=[zero];
  for(const i of I) for(const j of I)
    C=plus(C,times(E[i],E[j]).map(x=>scale(x,i===j?1:-1)));
  const polynomial=plus(times(C,C),E.reduce(times,[val(-64)]));
  const target=[-3,-6,0,4].map(val);
  assert.deepEqual(plus(times(times([val(1),val(2)],[val(1),val(2)]),[val(1),val(2)]),
    times(times([unit,unit],[unit,unit]),[val(-4),val(-4)])),target);
  assert(nonzero(polynomial.at(-1)));
  assert(remainder(polynomial,target).every(x=>!nonzero(x)));
  const derivative=polynomial.slice(1).map((v,i)=>scale(v,i+1));
  assert(remainder(derivative,target).some(nonzero));
  // Direct inverse (2T+1)/(1+T) for T=(a-1)/(2-a), then X=a^2/2
  assert.deepEqual(plus([val(-2),val(2)],[val(2),val(-1)]),[zero,unit]);
  assert.deepEqual(plus([val(-1),unit],[val(2),val(-1)]),[unit,zero]);
  assert.deepEqual(kmul([zero,zero,unit],[zero,zero,unit]),[zero,val(2),zero]);
  // On [0,2], b_j=N/D>1/4, D>1. Bound each |weight| by the sum below.
  const guard=1n+24n*weights.reduce((s,w)=>s+w.reduce((t,v,j)=>
    t+(v<0n?-v:v)*[1n,4n,9n,36n][j],0n),0n);
  assert(guard>1n && 12**2>5**3);
  console.log("inert 13,73; norm(b/120)",String(norm[0]),"rank 3; guard digits",String(guard).length);
  console.log("characteristic supports X,a,T,s:",
    support([-2,0,0,1].map(val)),support([-4,0,0,1].map(val)),support(target),support(target).map(i=>2*i));
  console.log("half product in T",support(polynomial),"target divides once");
}
endpoint();

// Matrix entries below are small residues. Each product is reduced immediately.
function checkRankLemma() {
  const p=37, m=16, n=15;
  const mod=x=>(x%p+p)%p;
  const inv=x=>{
    const i=range(p).find(i=>mod(x*i)===1);
    assert(i!==undefined);
    return i;
  };
  function rank(a) {
    a=a.map(row=>row.slice());
    let r=0;
    for(let i=0;i<a[0].length && r<a.length;i++){
      const s=a.findIndex((row,j)=>j>=r && row[i]);
      if(s<0) continue;
      [a[s],a[r]]=[a[r],a[s]];
      const inverse=inv(a[r][i]);
      for(let j=r+1;j<a.length;j++) if(a[j][i]) {
        const c=mod(a[j][i]*inverse);
        for(let l=i;l<a[j].length;l++) a[j][l]=mod(a[j][l]-c*a[r][l]);
      }
      r++;
    }
    return r;
  }
  function* subsets(end,size,start=0) {
    if(!size) { yield []; return; }
    for(let i=start;i<=end-size;i++)
      for(const tail of subsets(end,size-1,i+1)) yield [i,...tail];
  }
  // x lifts a residue of degree three plus 37 times an unramified generator.
  // delta=pi^3 with pi^16=37. Both reductions here are nonreduced.
  assert(range(p).every(x=>mod(x**3+x+3)));
  assert(3*11===2*m+1);
  let f=[1];
  for(let i=0;i<5;i++) {
    const g=Array(f.length+3).fill(0);
    f.forEach((v,j)=>{g[j]=mod(g[j]+3*v);g[j+1]=mod(g[j+1]+v);g[j+3]=mod(g[j+3]+v);});
    f=g;
  }
  assert(f.length===n+1 && f[n]===1);
  const next=v=>range(n).map(i=>mod((v[i-1]||0)-f[i]*v[n-1]));
  const powers=[range(n).map(i=>+(i===0))];
  while(powers.length<n+m) powers.push(next(powers.at(-1)));
  let checked=0;
  for(const sign of [1,-1]) {
    const c=[1];
    for(let i=1;i<m;i++) c.push(mod(c.at(-1)*mod(sign-2*i+2)*inv(2*i)));
    assert(c.every(Boolean));
    for(let j=1;j<m;j++) for(let d=1;d<=Math.min(j,m-j);d++)
      for(const indices of subsets(j,d)) {
        assert.equal(rank(range(d).map(h=>indices.map(i=>c[j+h-i]))),d);
        checked++;
      }
    const matrix=range(m).map(j=>powers[j].map(v=>mod(v*c[j])));
    assert.equal(rank(matrix),n);
    // D=<1,X>, V=<1,X>. Products in the length-16 truncation,
    // projected to degrees >=2. A quotient needs nullity >=16.
    const equations=[];
    for(let j=0;j<m;j++) for(let a=2;a<n;a++) equations.push(
      range(2*m).map(v=>{
        const b=v%2, i=(v-b)/2;
        return i>j?0:mod(c[j-i]*powers[j-i+b][a]);
      }));
    const nullity=2*m-rank(equations);
    assert(nullity<m);
    console.log("alpha="+sign+"/2, repeated cubic, order rank",rank(matrix),"nullity",nullity);
  }
  console.log("consecutive-row minors verified",checked);
  // Independent sign-product control (6). V=[1,x], D=[x^2].
  const slots=[1n,3n,4n];
  const d=slots.map((x,i)=>x*x*(slots[(i+2)%3]-slots[(i+1)%3]));
  const factors=z=>d.map((v,i)=>v*v*(z-slots[i]));
  const signProduct=z=>{
    const [a,b,c]=factors(z);
    return (a-b-c)**2n-4n*b*c;
  };
  const data=[0n,1n,2n,3n].map(signProduct);
  assert(data[2]-2n*data[1]+data[0]!==0n);
  assert.equal(data[3]-3n*data[2]+3n*data[1]-data[0],0n);
  // At 5 all three radicals are real. Evaluate in Q(sqrt(2)).
  const mulPair=([a,b],[c,e])=>[a*c+2n*b*e,a*e+b*c];
  let out=[1n,0n];
  for(const i of [-1n,1n]) for(const j of [-1n,1n])
    out=mulPair(out,[2n*d[0]+j*d[2],i*d[1]]);
  assert.deepEqual(out,[signProduct(5n),0n]);
  console.log("three-row sign product degree 2, value at 5",String(out[0]));
}
checkRankLemma();
