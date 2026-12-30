# Session 118: Nielsen class of (2^4 1, 3^2 1^3 outer, 2^4 1, 3^2 1^3 outer) in PGammaL(2,8); braid orbits; Hurwitz curve genus
import itertools, collections
src=open('/mnt/project/scripts_pgl117.py').read().split('s0=inv2[0]')[0]
exec(src)
Gl=G; idx={g:i for i,g in enumerate(Gl)}
def key(t):  # canonical rep under simultaneous conjugation
    best=None
    for h in Gl:
        hi=pinv(h)
        c=tuple(comp(comp(h,g),hi) for g in t)
        if best is None or c<best: best=c
    return best
tuples=[]
for g1 in inv2[:1]:
  for g2 in out3:
    g12=comp(g1,g2)
    for g3 in inv2:
      g4=pinv(comp(g12,g3))
      if ctype(g4)!=(3,3,1,1,1): continue
      tuples.append((g1,g2,g3,g4))
print("tuples with product 1:",len(tuples))
gen=[t for t in tuples if gen_order(list(t[:3]))==1512]
print("generating with g1=s0:",len(gen)," Nielsen classes (/24):",len(gen)/24)
# reps: fix g1 = inv2[0] to reduce, then canonicalise under centraliser... simpler: canonical keys of a sample
reps=set()
for t in gen:
    if t[0]!=inv2[0]: continue
    reps.add(key(t))
reps=sorted(reps); print("classes:",len(reps))
R={r:i for i,r in enumerate(reps)}
# braid generators acting on (g1..g4): sigma_i: (gi, gi+1) -> (gi gi+1 gi^-1, gi)
def sig(t,i):
    t=list(t); a,b=t[i],t[i+1]; t[i]=comp(comp(a,b),pinv(a)); t[i+1]=a; return tuple(t)
def perm_from(f):
    return [R[key(f(r))] for r in reps]
# pure braids preserving the class pattern (2,3,2,3): sigma_i^2 and sigma_1 sigma_2 ... use generators of the
# mapping class group of the 4-punctured sphere fixing labels: x = sigma_1^2, y = sigma_2^2 (and sigma_3^2 = x via relation)
x=perm_from(lambda t: sig(sig(t,0),0))
y=perm_from(lambda t: sig(sig(t,1),1))
z=perm_from(lambda t: sig(sig(t,2),2))
def cyc(p):
    seen=set(); c=[]
    for s in range(len(p)):
        if s in seen: continue
        l=0;q=s
        while q not in seen: seen.add(q); q=p[q]; l+=1
        c.append(l)
    return sorted(c,reverse=True)
def compp(p,q): return [p[q[i]] for i in range(len(p))]
xy=compp(x,y)
print("x cycles",cyc(x)); print("y cycles",cyc(y)); print("z cycles",cyc(z)); print("(xy) cycles",cyc(xy))
# orbits
orb=list(range(len(reps)))
def find(a):
    while orb[a]!=a: a=orb[a]
    return a
for p in (x,y,z):
    for i in range(len(p)): orb[find(i)]=find(p[i])
O=collections.Counter(find(i) for i in range(len(reps))); print("orbits:",list(O.values()))
# per-orbit cycle types and genus of each Hurwitz component over the modulus line
roots=sorted(set(find(i) for i in range(len(reps))))
for r0 in roots:
    S=[i for i in range(len(reps)) if find(i)==r0]
    def cy(p):
        seen=set(); c=[]
        for s in S:
            if s in seen: continue
            l=0;q=s
            while q not in seen: seen.add(q); q=p[q]; l+=1
            c.append(l)
        return sorted(c,reverse=True)
    cs=[cy(x),cy(y),cy(xy)]
    ind=sum(sum(l-1 for l in c) for c in cs)
    print("orbit size",len(S),"cycles",cs,"genus",(-2*len(S)+ind)//2+1, "g2 cosets", set(reps[i][1] in PSL for i in S), "frob of g2", set(tuple(sorted(ctype(reps[i][1]))) for i in S))
