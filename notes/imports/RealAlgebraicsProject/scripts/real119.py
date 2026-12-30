import numpy as np, pickle
exec(open('rt119.py').read())
d=pickle.load(open('perm119.pkl','rb')); keys=d['keys']; found=d['found']; M0=np.exp(1.4j)
K={k:i for i,k in enumerate(keys)}
def conjcover(z,m):
    a,b,t,k=unpack(z)
    # g(x) = m conj(phi(conj x)): triple points over m are conj(t3), conj(t4); rescale so that conj(t3) -> 1
    s=np.conj(t[2]); a2,b2=np.conj(a)/s,np.conj(b)/s; t2=np.array([np.conj(t[3]),np.conj(t[0]),np.conj(t[1])])/s
    k2=m*np.conj(k)*s
    w=np.concatenate([a2,b2,t2,[k2]]); w,ok=newton(w,m); return w
cj=[K.get(key(conjcover(found[k],M0)),'?') for k in keys]
print("conjugation permutation:",cj)
real=[i for i in range(24) if cj[i]==i]; print("real covers:",real)
for i in real:
    z=found[keys[i]]
    # count real fibre points: real structure x -> ? ; count solutions of phi(x)=lam on the fixed circle: use all roots and test conj-invariance
    a,b,t,k=unpack(z)
    P=np.polynomial.polynomial
    N=k*P.polymulx(P.polyfromroots(np.concatenate([b,b]))); Dn=P.polyfromroots(np.concatenate([a,a]))
    for lam in (0.5,2.0,-0.5,-2.0):
        L=lam*np.sqrt(M0)   # points on the real circle |lambda| fixed? real circle of lambda -> m conj(lambda) is lambda in sqrt(m)*R
        r=P.polyroots(P.polysub(N,L*Dn))
        # the x-involution: x -> s conj(x) with s from the cover's symmetry: find s mapping root set to itself
        print(i,"lam=%.1f*sqrt(m):"%lam,np.round(r,3))
    print()
