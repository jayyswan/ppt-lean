# Session 118: numerical monodromy of phi = x B^2/A^2 over its 4 branch points (0, oo, e^{+-i th}); group order by closure
import numpy as np, pickle, sys
from numpy.polynomial import polynomial as Pn
from rfilt118 import rpolys, genuine, nreal
def fibre(N,D,lam):
    f=N-lam*np.concatenate([D,[0]]); return np.roots(f[::-1])
def track(N,D,path,base,steps=4000):
    r=fibre(N,D,path(0)); cur=r.copy()
    for k in range(1,steps+1):
        new=fibre(N,D,path(k/steps))
        # match by nearest (assignment greedy with check)
        perm=[int(np.argmin(abs(new-c))) for c in cur]
        if len(set(perm))<9: return None
        cur=new[perm]
    return [int(np.argmin(abs(base-c))) for c in cur]
def monodromy(z,th,lam0=0.5,r=0.15):
    A,B=rpolys(z); N=Pn.polymulx(Pn.polymul(B,B)); D=Pn.polymul(A,A)
    base=fibre(N,D,lam0)
    gens={}
    for name,c in (("0",0.0),("e",np.exp(1j*th)),("ebar",np.exp(-1j*th))):
        d=(lam0-c)/abs(lam0-c) if c!=0 else 1.0
        rr=min(r,abs(lam0-c)/2) if c!=0 else lam0/2
        st=c+rr*d
        def path(s,c=c,d=d,rr=rr,st=st):
            if s<0.25: return lam0+(st-lam0)*4*s
            if s<0.75: return c+rr*d*np.exp(2j*np.pi*(2*s-0.5))
            return st+(lam0-st)*(4*s-3)
        gens[name]=track(N,D,path,base)
    return base,gens
def ctype(p):
    seen=set(); c=[]
    for s in range(len(p)):
        if s in seen: continue
        l=0;q=s
        while q not in seen: seen.add(q); q=p[q]; l+=1
        c.append(l)
    return sorted(c,reverse=True)
def gorder(gens):
    S={tuple(range(9))}; fr=[tuple(range(9))]
    while fr:
        nw=[]
        for x in fr:
            for g in gens:
                y=tuple(g[x[i]] for i in range(9))
                if y not in S: S.add(y); nw.append(y)
        fr=nw
        if len(S)>200000: return ">200000"
    return len(S)
if __name__=="__main__":
    th,U=pickle.load(open(sys.argv[1],'rb'))
    for z in U:
        base,g=monodromy(z,th)
        print({k:ctype(v) if v else None for k,v in g.items()}, "group order", gorder([v for v in g.values() if v]))
