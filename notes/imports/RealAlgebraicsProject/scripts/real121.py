# Session 121: find the real covers among the 24 (conjugation-invariant), count real fibre points; save cover18.npy
import numpy as np, pickle
exec(open('rt119.py').read())
d=pickle.load(open('fib119.pkl','rb')); found=d['found']; keys=list(found); M0=np.exp(1.4j)
K={k:i for i,k in enumerate(keys)}
def conjcover(z,m):
    a,b,t,k=unpack(z)
    s=np.conj(t[2]); a2,b2=np.conj(a)/s,np.conj(b)/s; t2=np.array([np.conj(t[3]),np.conj(t[0]),np.conj(t[1])])/s
    w=np.concatenate([a2,b2,t2,[m*np.conj(k)*s]]); w,ok=newton(w,m); return w
P=np.polynomial.polynomial
for i,kk in enumerate(keys):
    z=found[kk]
    if K.get(key(conjcover(z,M0)))!=i: continue
    a,b,t,k=unpack(z)
    N=k*P.polymulx(P.polyfromroots(np.concatenate([b,b]))); Dn=P.polyfromroots(np.concatenate([a,a]))
    # real structure on x: x -> kappa conj(x); find kappa from the fibre over lambda = -0.5 sqrt(m)
    for lam in (-0.5,-2.0,0.5,2.0):
        r=P.polyroots(P.polysub(N,lam*np.sqrt(M0)*Dn))
        # kappa: the roots set is invariant under x -> kappa conj x; estimate kappa from the simple point 0? use a: a-set invariant
        kap=None
        for c in [a[0]/np.conj(aa) for aa in a]:
            if all(np.min(np.abs(c*np.conj(a)-aj))<1e-6 for aj in a) and all(np.min(np.abs(c*np.conj(b)-bj))<1e-6 for bj in b): kap=c
        nre=sum(1 for x in r if abs(x-kap*np.conj(x))<1e-7*(1+abs(x))) if kap is not None else -1
        print(i,"lam=%.1f*sqrt(m)"%lam,"kappa",np.round(kap,6),"real pts",nre)
    np.save('cover_%d.npy'%i,z)
