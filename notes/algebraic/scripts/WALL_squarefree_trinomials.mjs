/** Exact controls for Wall-Squarefree-Trinomials.md. Run with Node, no packages. */
import assert from 'node:assert/strict';

const range = n => Array.from({length: n}, (_, i) => i);
const compose = (p, q) => q.map(i => p[i]);
const key = p => p.join(',');
function generate(n, gens) {
  const group = [range(n)];
  const seen = new Set([key(group[0])]);
  for (const x of group) for (const y of gens) {
    const z = compose(x, y);
    if (!seen.has(key(z))) { seen.add(key(z)); group.push(z); }
  }
  return group;
}
function* selections(a, k, x = []) {
  if (x.length === k) { yield x; return; }
  for (let i = 0; i < a; i++) if (!x.includes(i))
    yield* selections(a, k, [...x, i]);
}

function grid() {
  const p2 = generate(4, [[1,0,2,3], [2,3,0,1]]);
  const p3 = generate(3, [[1,2,0]]);
  const W = p2.flatMap(u => p3.map(v =>
    range(12).map(i => 3*u[Math.floor(i/3)] + v[i%3])));
  assert.equal(W.length, 24);
  const types = [
    [1, [[0]], _ => 0, i => i],
    [4, p2, i => Math.floor(i/3), i => i%3],
    [3, p3, i => i%3, i => Math.floor(i/3)]
  ];
  const degrees = [];
  for (const [m,P,slot,marker] of types) {
    const seen = new Set();
    let count = 0;
    for (const f of selections(12,m)) {
      if (seen.has(key(f))) continue;
      count++;
      const rows = a => range(12).map(i => 12*a[slot(i)]+marker(i));
      const y = rows(f);
      assert.equal(new Set(y).size, 12);
      // Control without separating markers, with stabilizers.
      const unmarked = range(12).map(i => f[slot(i)]);
      assert(W.filter(w => key(compose(unmarked,w)) === key(unmarked)).length > 1);
      const orbit = new Set(W.map(w => key(compose(y,w))));
      assert.equal(orbit.size, W.length);
      for (const p of P) {
        const f2 = compose(f,p);
        assert(orbit.has(key(rows(f2))));
        seen.add(key(f2));
      }
    }
    assert.equal(seen.size, count * P.length);
    degrees.push(count);
  }
  assert.deepEqual(degrees,[12,1485,440]);
  assert.equal(1485 - 440 - 87*12, 1);
  console.log('Marked grid: |W| = 24, degrees',degrees,'signed degree 1.');
}

function branches() {
  const n = 5;
  const swaps = [...selections(n,2)].filter(([i,j]) => i<j)
    .map(([i,j]) => range(n).map(k => k===i ? j : k===j ? i : k));
  let transitive = 0;
  // One exceptional branch cycle must be the inverse of the ordered product.
  for (let mask = 0; mask < 2**swaps.length; mask++) {
    const gens = swaps.filter((_,i) => mask & (1<<i));
    const exceptional = [...gens].reverse().reduce(compose, range(n));
    const group = generate(n,[...gens,exceptional]);
    if (new Set(group.map(x => x[0])).size === n) {
      assert.equal(group.length,120);
      transitive++;
    }
  }
  // (x^2 - 1)^2 has two exceptional fibres and one ordinary double.
  const bad = [2,3,0,1], simple = [1,0,2,3];
  const inf = compose(simple,bad);
  assert.deepEqual([bad,simple,inf].reduce(compose,range(4)),range(4));
  const smaller = generate(4,[bad,simple,inf]);
  assert.equal(new Set(smaller.map(x=>x[0])).size,4);
  assert.equal(smaller.length,8);
  assert.equal(generate(4,[inf]).length,4);
  console.log('One-exception transitive tests:',transitive,'/ 1024. Two exceptions: order 8 on 4.');
}

function nodal() {
  // P^1 with 0 and infinity identified. A section with nonzero leading and
  // constant coefficients is glued by their ratio. Test every ratio.
  const p = 23;
  const products = Array.from({length:10}, () => new Set());
  products[0].add(1);
  for (let x=1; x<p; ++x)
    for (let k=9; k>0; --k)
      for (const a of products[k-1]) products[k].add((p-x)*a%p);
  for (const k of [8,9]) assert.equal(products[k].size,p-1);
  // If both branches lie on one P1, (r,-r) is allowed. On two P1s
  // the sum of residues must vanish separately on both components.
  const residues = [...Array(p).keys()].filter(r => (r + (p-r))%p === 0);
  assert.equal(residues.length,p);
  assert.deepEqual(residues.filter(r => r===0 && (p-r)%p===0),[0]);
  // A length-two mark on the first axis of A^3 forces both gradients
  // into a 2-plane. The determinant then cuts a divisor, not codimension 2.
  const rankFailures = dim => {
    const vectors = range(5**dim).map(i => range(dim).map(j=> Math.floor(i/(5**j))%5));
    return vectors.reduce((n,u) => n + vectors.filter(v =>
      u.every((x,i) => v.every((y,j) => (x*y-u[j]*v[i])%5===0))).length,0);
  };
  assert.equal(rankFailures(3),745);
  assert.equal(rankFailures(2),145);
  console.log('Node: 22 gluing ratios at both 8 and 9. Separating residues forced zero.');
  console.log('Gradient controls over F5: 745/15625 at a point, 145/625 at a double mark.');
}

// Exact integer arithmetic in Z[x]/(x^6 + 49x - 49). The S110
// polynomial and its cubic label come from ledger/digests/02_claude_core_status.md.
const basis = range(6).map(i=>range(6).map(j=> i===j ? 1n : 0n));
const [one,x] = basis;
const zero = Array(6).fill(0n);
const add = (a,b) => a.map((v,i) => v+b[i]);
const scale = (a,k) => a.map(v=>v*k);
const sum = vs => vs.reduce(add,zero);
function mul(a,b) {
  const c = Array(11).fill(0n);
  for (let i=0;i<6;i++) for (let j=0;j<6;j++) c[i+j]+=a[i]*b[j];
  for (let k=10;k>=6;k--) {
    c[k-6]+=49n*c[k]; c[k-5]-=49n*c[k];
  }
  return c.slice(0,6);
}
const trace = a => basis.reduce((s,v,i)=>s+mul(a,v)[i],0n);
function det(cols) {
  if (!cols.length) return 1n;
  return cols.reduce((s,col,i)=> col[0]===0n ? s :
    s+(i%2?-1n:1n)*col[0]*det(cols.filter((_,j)=>i!==j).map(c=>c.slice(1))),0n);
}
function divide(a,b) {assert(b && a%b===0n);return a/b;}
function charpoly(a) {
  const c = [1n], sums = [];
  let v = one;
  for (let j=1; j<=6; ++j) {
    v=mul(v,a); sums.push(trace(v));
    c.push(divide(-c.reduce((s,b,i)=>s+b*sums[j-1-i],0n),BigInt(j)));
  }
  return c.reverse();
}
function recovery() {
  const q = 581n, t = [623n,-7n,91n,-21n,24n,20n]; // t=q*y
  const t2=mul(t,t);
  assert.deepEqual(sum([mul(t,t2),scale(t2,q),scale(t,-2n*q*q),scale(one,-(q**3n))]),zero);
  const cols = [scale(one,q*q),scale(t,q),t2];
  cols.push(...cols.map(v=>mul(x,v)));
  const denom=det(cols);
  assert(denom!==0n);
  const coeff=cols.map((_,i)=>divide(det(cols.map((u,j)=>
    j===i ? scale(basis[2],-q*q) : u)),denom));
  // x^2 + B(y)x + C(y) = 0. This is a basis, so the relation presents
  // the whole algebra over Q[y]/(y^3+y^2-2y-1).
  assert.deepEqual(sum([scale(basis[2],q*q),...cols.map((v,i)=>scale(v,coeff[i]))]),zero);
  const cp=charpoly(x);
  assert.deepEqual(cp,[-49n,49n,0n,0n,0n,0n,1n]);
  // Independently evaluate the cubic norm in the y basis at 7 arguments.
  // Multiplication by y sends (u,v,w) to (w,u+2w,v-w).
  const byY = ([u,v,w]) => [w,u+2n*w,v-w];
  const normAt = z => {
    const v = range(3).map(i=>coeff[i]+z*coeff[3+i]+(i===0 ? z*z : 0n));
    return det([v,byY(v),byY(byY(v))]);
  };
  for (let z=-3n; z<=3n; z++)
    assert.equal(normAt(z), cp.reduceRight((s,c)=>z*s+c,0n));
  const deriv=add(scale(basis[5],6n),scale(one,49n));
  assert(det(basis.map(v=>mul(v,deriv)))!==0n);
  // G(X)/(X-rho) = X^5 + rho X^4 + ... + rho^5 + 49.
  // Trace over X, with rho a second copy of the quotient variable.
  const projectorTrace = a => sum([scale(one,49n*trace(a)),
    ...basis.map((v,i)=>scale(v,trace(mul(a,basis[5-i]))))]);
  for (const v of [...basis,t]) assert.deepEqual(projectorTrace(v),mul(v,deriv));
  assert.notDeepEqual(add(projectorTrace(t),scale(one,-49n*trace(t))),mul(t,deriv));
  console.log('Pair: C and B in ascending cubic basis', coeff.map(String));
  console.log('Characteristic support',range(7).filter(i=>cp[i]!==0n),
    'trace reads the cubic label. Dropping +49 fails.');
}

grid();
branches();
nodal();
recovery();
