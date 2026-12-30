import numpy as np, pickle
from numpy.polynomial import polynomial as Pn
from mono118 import fibre, track, ctype, gorder
from sys118 import polys, genuine
def cmonodromy(z,m,lam0=None):
    A,B,Q1,Q2=polys(z); N=Pn.polymulx(Pn.polymul(B,B)); D=Pn.polymul(A,A)
    pts=[0,m,1]
    if lam0 is None: lam0=0.37+0.11j*np.sign(np.imag(m)+1e-9)*-1  # generic base point
    base=fibre(N,D,lam0); gens=[]
    for c in pts:
        dist=min(abs(c-q) for q in pts if q!=c); rr=min(dist,abs(lam0-c))/3
        d=(lam0-c)/abs(lam0-c); st=c+rr*d
        def path(s,c=c,d=d,rr=rr,st=st):
            if s<0.25: return lam0+(st-lam0)*4*s
            if s<0.75: return c+rr*d*np.exp(2j*np.pi*(2*s-0.5))
            return st+(lam0-st)*(4*s-3)
        gens.append(track(N,D,path,base))
    return gens
if __name__=="__main__":
    M0,S,P=pickle.load(open('orb118b.pkl','rb'))
    for i,z in enumerate(S):
        if not genuine(z,M0): continue
        g=cmonodromy(z,M0)
        if None in g: print(i,"track fail"); continue
        print(i,[ctype(x) for x in g],"order",gorder(g))
