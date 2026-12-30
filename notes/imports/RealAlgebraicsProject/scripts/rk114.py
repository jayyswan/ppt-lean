import itertools, random, sys, time
from flint import nmod_mat, nmod_poly
p=1000000007  # = -1 mod 9
inv2=pow(2,p-2,p)
# roots of 8x^3-6x-1 and 8x^3-6x+1 mod p
def roots(cs):
    return sorted(int(r) for r in [x for x in range(0)]) 
def croots(c0):
    f=nmod_poly([c0,-6,0,8],p)
    rs=[int(r[0]) for r in f.roots()]
    assert len(rs)==3; return rs
rm=croots(-1); rp=croots(1)
base_minus=[p-1, inv2,inv2]+[r for r in rm for _ in (0,1)]       # roots of T9+1
base_plus=[1, p-inv2,p-inv2]+[r for r in rp for _ in (0,1)]      # roots of T9-1
def orbit(v):
    return set(itertools.permutations(v))
# too many perms (9!) - generate distinct arrangements smartly
def arrangements(v):
    from collections import Counter
    cnt=Counter(v); keys=list(cnt); n=len(v); out=[]
    def rec(cur):
        if len(cur)==n: out.append(tuple(cur)); return
        for k in keys:
            if cnt[k]>0:
                cnt[k]-=1; cur.append(k); rec(cur); cur.pop(); cnt[k]+=1
    rec([]); return out
S=arrangements(base_minus)+arrangements(base_plus)
print(len(S))
# check power sums k=1..7 equal between both and p8 equal
for k in range(1,10):
    print(k, sum(pow(v,k,p) for v in base_minus)%p, sum(pow(v,k,p) for v in base_plus)%p)
d=int(sys.argv[1])
bounds=[0,1,2,3,4,5,6,99,99]
mons=[m for m in itertools.product(*[range(min(b,d)+1) for b in bounds]) if sum(m)<=d]
N=len(mons); print('d',d,'N',N)
random.seed(1)
pts=random.sample(S, min(len(S), N+2000)) if len(sys.argv)<3 else S
t=time.time()
# build power tables
rows=[]
for y in pts:
    pw=[[1]*(d+1) for _ in range(9)]
    for i in range(9):
        for j in range(1,d+1): pw[i][j]=pw[i][j-1]*y[i]%p
    row=[]
    for m in mons:
        v=1
        for i in range(9):
            if m[i]: v=v*pw[i][m[i]]%p
        row.append(v)
    rows.append(row)
M=nmod_mat(rows,p)
print('rank',M.rank(),'of',N,'points',len(pts),time.time()-t)
