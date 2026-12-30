# Session 119: complete the fibre over M0 = e^{1.4i} by monodromy loops around m = 0 and m = 1 (root coordinates).
import numpy as np, pickle, sys
exec(open('rt119.py').read())
M0=np.exp(1.4j); r0=0.5; r1=0.3
u1=(M0-1)/abs(M0-1)
def seg(p,q): return lambda s:p+(q-p)*s
def loop0(z,sgn=1):
    z=follow(z,seg(M0,r0*M0)); z=follow(z,lambda s:r0*M0*np.exp(sgn*2j*np.pi*s),h0=1/400); return follow(z,seg(r0*M0,M0))
def loop1(z,sgn=1):
    P1=1+r1*u1; z=follow(z,seg(M0,P1)); z=follow(z,lambda s:1+r1*u1*np.exp(sgn*2j*np.pi*s),h0=1/400); return follow(z,seg(P1,M0))
import time; T0=time.time()
S=list(np.load('seeds119.npy'))
found={}; 
for z in S: found[key(z)]=z
queue=list(found.keys()); perm={}
while queue:
    kz=queue.pop(0); z=found[kz]
    for name,L in (("x",lambda z:loop0(z,1)),("y",lambda z:loop1(z,1))):
        try: w=L(z)
        except RuntimeError as e: print("fail",name,e,flush=True); continue
        kw=key(w); perm[(name,kz)]=kw; print(name,len(perm),"%.0fs"%(time.time()-T0),flush=True)
        if kw not in found:
            found[kw]=w; queue.append(kw); print("new cover; total",len(found),flush=True)
        pickle.dump(dict(found=found,perm=perm),open("fib119.pkl","wb"))
print("total covers",len(found))
pickle.dump(dict(found=found,perm=perm),open('fib119.pkl','wb'))
