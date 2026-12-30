# Session 118: full PGammaL(2,8) solution set at M0 = e^{1.4 i} by monodromy loops + real-structure conjugation
import pickle,numpy as np,sys,time
from sys118 import *
from cmono118 import cmonodromy
from mono118 import gorder
M0,S0=pickle.load(open('orb118c.pkl','rb'))
th=np.angle(M0)/2; e=np.exp(1j*th)
def conjz(z):
    a=np.array(z[0:4]); b=np.array(z[4:8]); k=np.arange(4)
    ar=np.conj(a*e**(k-4))/e**(k-4); br=np.conj(b*e**(k-4))/e**(k-4)
    u0,u1,v0,v1=z[8:12]
    # Q1 real form: (u1 e^{-i th}, u0 e^{-2 i th}); Q2: (v1 e^{-i th}, v0 e^{-2i th})
    nu1=np.conj(v1/e)*e; nu0=np.conj(v0/e**2)*e**2; nv1=np.conj(u1/e)*e; nv0=np.conj(u0/e**2)*e**2
    return np.concatenate([ar,br,[nu0,nu1,nv0,nv1]])
S=[z for z in S0 if genuine(z,M0)]
def ident(w):
    for i,u in enumerate(S):
        if np.linalg.norm(w-u)<1e-6*(1+np.linalg.norm(w)): return i
    return None
def add(w):
    w,ok=newton(w,M0,it=30,tol=1e-13)
    if not genuine(w,M0): return None
    j=ident(w)
    if j is None: S.append(w); return len(S)-1
    return j
for z in list(S): add(conjz(z))
print("after conj",len(S),flush=True)
def circ(c,r):
    d=(M0-c)/abs(M0-c); st=c+r*d
    def path(s):
        if s<1/3: return M0+(st-M0)*3*s
        if s<2/3: return c+r*d*np.exp(2j*np.pi*(3*s-1))
        return st+(M0-st)*(3*s-2)
    return path
loops=[[circ(0,r) for r in (0.3,0.45,0.6,0.2,0.75)],[circ(1,r) for r in (0.3,0.45,0.6,0.2,0.75)]]
i=0; t0=time.time()
while i<len(S) and time.time()-t0<1700:
    for L in loops:
        for Lr in L:
            try:
                w=follow(S[i],Lr,nsteps=1500)
                if genuine(w,M0): add(w); add(conjz(w)); break
            except Exception: pass
    print(i,len(S),round(time.time()-t0),flush=True); i+=1
    pickle.dump((M0,S),open('orb118c.pkl','wb'))
