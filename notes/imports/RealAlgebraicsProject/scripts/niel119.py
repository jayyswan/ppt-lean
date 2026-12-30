# Session 119: relabelling action on the Nielsen class of (2^4 1, 3^2 1^3_out, 2^4 1, 3^2 1^3_out) in PGammaL(2,8);
# reduced Hurwitz curve H' ; components vs outer coset at p1.
import itertools, collections
exec(open('cyc117.py').read().split('types={}')[0])
src=open('/mnt/project/scripts_pgl117.py').read().split('s0=inv2[0]')[0]
src=src.replace("exec(open('cyc117.py').read().split('types={}')[0])","")
exec(src)
frob={}
for m in itertools.product(range(8),repeat=4):
    a,b,c,d=m
    if mul(a,d)^mul(b,c)==0: continue
    for f in (0,1,2): frob[perm_of(m,f)]=f
Gl=G
def key(t):
    best=None
    for h in Gl:
        hi=pinv(h); c=tuple(comp(comp(h,g),hi) for g in t)
        if best is None or c<best: best=c
    return best
gen=[]
for g2 in out3:
    g12=comp(inv2[0],g2)
    for g3 in inv2:
        g4=pinv(comp(g12,g3))
        if ctype(g4)!=(3,3,1,1,1): continue
        t=(inv2[0],g2,g3,g4)
        if gen_order(list(t[:3]))==1512: gen.append(t)
reps=sorted(set(key(t) for t in gen)); R={r:i for i,r in enumerate(reps)}; N=len(reps); print("classes",N)
def sig(t,i):
    t=list(t); a,b=t[i],t[i+1]; t[i]=comp(comp(a,b),pinv(a)); t[i+1]=a; return tuple(t)
P=lambda f:[R[key(f(r))] for r in reps]
x=P(lambda t: sig(sig(t,0),0)); y=P(lambda t: sig(sig(t,1),1)); z=P(lambda t: sig(sig(t,2),2))
iota=P(lambda t:(t[2],t[3],t[0],t[1]))          # x -> m/x : 0<->oo, p1<->p2 (rotation by two places)
cp=lambda p,q:[p[q[i]] for i in range(N)]
print("x==z:",x==z," iota^2=id:",cp(iota,iota)==list(range(N)))
print("iota commutes with x,y:",cp(iota,x)==cp(x,iota),cp(iota,y)==cp(y,iota))
print("iota fixed points:",sum(iota[i]==i for i in range(N)))
# components
par=list(range(N))
def f_(a):
    while par[a]!=a: a=par[a]
    return a
for p in (x,y):
    for i in range(N): par[f_(i)]=f_(p[i])
comp_=[f_(i) for i in range(N)]; cs=sorted(set(comp_))
for c in cs:
    S=[i for i in range(N) if comp_[i]==c]
    print("component",cs.index(c),"size",len(S),"frob coset at p1:",collections.Counter(frob[reps[i][1]] for i in S),
          "at p2:",collections.Counter(frob[reps[i][3]] for i in S), "iota preserves:", all(comp_[iota[i]]==c for i in S))
    # quotient by iota (if preserved)
    if all(comp_[iota[i]]==c for i in S):
        orbs=sorted(set(tuple(sorted({i,iota[i]})) for i in S)); O={o:k for k,o in enumerate(orbs)}
        def ind(p):
            q=[O[tuple(sorted({p[o[0]],iota[p[o[0]]]}))] for o in orbs]
            seen=set(); cyc=[]
            for s in range(len(q)):
                if s in seen: continue
                l=0;r=s
                while r not in seen: seen.add(r); r=q[r]; l+=1
                cyc.append(l)
            return sorted(cyc,reverse=True)
        xy=cp(x,y)
        ct=[ind(x),ind(y),ind(xy)]
        tot=sum(sum(l-1 for l in c) for c in ct)
        print("  H_c/iota: degree",len(orbs),"over m-line; cycles",ct,"genus",(-2*len(orbs)+tot)//2+1)
# ---- reduced Hurwitz curve H' = H_0 / tau_0, a degree-24 cover of the mu-line (mu = (m + 1/m)/2) ----
# orbifold base: cusp mu = oo (m -> 0, monodromy x), order-2 point mu = -1 (m = -1, the half-twist
# Delta = sigma1 sigma2 sigma1 swapping 0 <-> oo), cusp mu = 1 (m = 1).
D=P(lambda t: sig(sig(sig(t,0),1),0))
print("Delta^2 = id:",cp(D,D)==list(range(N)))
for c in cs:
    S=[i for i in range(N) if comp_[i]==c]
    print("component",cs.index(c),": Delta preserves:",all(comp_[D[i]]==c for i in S))
    def cyc(p):
        seen=set(); out=[]
        for s in S:
            if s in seen: continue
            l=0;r=s
            while r not in seen: seen.add(r); r=p[r]; l+=1
            out.append(l)
        return sorted(out,reverse=True)
    for name,g1 in (("x",x),("y",y)):
        for nm,g in ((name+"*D",cp(g1,D)),("D*"+name,cp(D,g1))):
            print("  ",nm,cyc(g))
    cx,cd,cxd=cyc(x),cyc(D),cyc(cp(x,D))
    tot=sum(sum(l-1 for l in cc) for cc in (cx,cd,cxd))
    print("  x",cx," Delta",cd," (x Delta)",cxd,"  genus of H' =",(-2*len(S)+tot)//2+1)
    # transitivity of <x, Delta> on S
    seen={S[0]}; fr=[S[0]]
    while fr:
        a=fr.pop()
        for g in (x,D):
            if g[a] not in seen: seen.add(g[a]); fr.append(g[a])
    print("  transitive:",len(seen)==len(S))
import pickle; pickle.dump(dict(reps=reps,x=x,y=y,D=D,iota=iota,comp=comp_,frob={i:frob[reps[i][1]] for i in range(N)}),open('niel119.pkl','wb'))
