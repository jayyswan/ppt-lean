# Session 117: (2, 3_out) generation of PGammaL(2,8) and the genus-0 real family of signature
# (2^4 1, 3^2 1^3, 2^4 1, 3^2 1^3) with the two outer order-3 points complex conjugate (exact).
# Real structure with base point on the interval between the two real involution points and
# complex conjugation trivial there: g_{-i} = g_i^{-1}, g_{+1} = g_i g_{-1} g_i^{-1} (relation
# g_{+1} g_i g_{-1} g_{-i} = 1), so such a family exists iff an involution s and an outer element u
# of type 3^2 1^3 generate PGammaL(2,8).
import itertools, collections
exec(open('cyc117.py').read().split('types={}')[0])   # field arithmetic and mob()
def perm_of(m,f): return tuple(mob(m,x,f) for x in range(9))
G=set()
for m in itertools.product(range(8),repeat=4):
    a,b,c,d=m
    if mul(a,d)^mul(b,c)==0: continue
    for f in (0,1,2): G.add(perm_of(m,f))
G=sorted(G); print("|PGammaL(2,8)| =", len(G))
def comp(p,q): return tuple(p[q[i]] for i in range(9))   # p after q
def pinv(p):
    r=[0]*9
    for i,x in enumerate(p): r[x]=i
    return tuple(r)
def ctype(p):
    seen=set(); ct=[]
    for s in range(9):
        if s in seen: continue
        l=0;y=s
        while y not in seen: seen.add(y); y=p[y]; l+=1
        ct.append(l)
    return tuple(sorted(ct,reverse=True))
ident=tuple(range(9))
# PSL(2,8) = commutator subgroup = elements with frob 0; recompute as the set of perm_of(m,0)
PSL=set(perm_of(m,0) for m in itertools.product(range(8),repeat=4) if mul(m[0],m[3])^mul(m[1],m[2]))
print("|PSL(2,8)| =", len(PSL))
inv2=[g for g in G if ctype(g)==(2,2,2,2,1)]
out3=[g for g in G if ctype(g)==(3,3,1,1,1)]
print("involutions:", len(inv2), " all inner:", all(g in PSL for g in inv2), "; outer 3^2 1^3:", len(out3), " none inner:", not any(g in PSL for g in out3))
def gen_order(gens):
    S={ident}; frontier=[ident]
    while frontier:
        new=[]
        for x in frontier:
            for g in gens:
                y=comp(g,x)
                if y not in S: S.add(y); new.append(y)
        frontier=new
    return len(S)
s0=inv2[0]
cnt=collections.Counter()
for u in out3:
    cnt[gen_order([s0,u])]+=1
print("orders of <s0, u> over all outer 3^2 1^3 u:", dict(cnt))
# one generating pair: check the four local monodromies and Riemann-Hurwitz for the root curve
u=[u for u in out3 if gen_order([s0,u])==1512][0]
gp1=comp(comp(u,s0),pinv(u)); gi=u; gm1=s0; gmi=pinv(u)
prod=comp(gp1,comp(gi,comp(gm1,gmi)))
print("types at +1, i, -1, -i:", ctype(gp1), ctype(gi), ctype(gm1), ctype(gmi), " product = 1:", prod==ident)
ind=lambda p: 9-len(ctype(p))
print("root-curve genus: 2g-2 = -18 +", sum(ind(p) for p in (gp1,gi,gm1,gmi)))
# Galois closure genus (|G| = 1512): 2G-2 = 1512*(-2 + sum(1 - 1/ord))
from fractions import Fraction as Fr
def order(p):
    k=1;q=p
    while q!=ident: q=comp(p,q); k+=1
    return k
chi=1512*(-2+sum(1-Fr(1,order(p)) for p in (gp1,gi,gm1,gmi)))
print("Galois closure genus:", chi/2+1)
# real points on the other interval (through infinity): conjugation acts there as gp1-type involution
print("fixed points of g_{+1} (real points on the outer interval):", sum(1 for i in range(9) if gp1[i]==i))
