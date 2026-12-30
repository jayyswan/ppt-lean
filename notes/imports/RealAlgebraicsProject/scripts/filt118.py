import numpy as np, pickle, sys, glob
from numpy.polynomial import polynomial as Pn
def unpack(z):
    a1,a2,a3,b0,b1,b2,b3,u0,u1,v0,v1=z[:11]
    A=np.array([1,a1,a2,a3,1]); B=np.array([b0,b1,b2,b3,1])  # low->high
    return A,B,np.array([u0,u1,1]),np.array([v0,v1,1])
def mindist(r1,r2):
    return min(abs(a-b) for a in r1 for b in r2)
def good(z,tol=1e-5):
    A,B,Q1,Q2=unpack(z)
    rA=Pn.polyroots(A); rB=Pn.polyroots(B); r1=Pn.polyroots(Q1); r2=Pn.polyroots(Q2)
    allr=list(rA)+list(rB)+list(r1)+list(r2)+[0]
    d=min(abs(allr[i]-allr[j]) for i in range(len(allr)) for j in range(i))
    if d<tol: return None
    N=Pn.polymulx(Pn.polymul(B,B)); D=Pn.polymul(A,A)
    p=[Pn.polyval(r1[0],N)/Pn.polyval(r1[0],D), Pn.polyval(r2[0],N)/Pn.polyval(r2[0],D)]
    p+= [Pn.polyval(r1[1],N)/Pn.polyval(r1[1],D), Pn.polyval(r2[1],N)/Pn.polyval(r2[1],D)]
    if abs(p[0]-p[2])>1e-6*abs(p[0]) or abs(p[1]-p[3])>1e-6*abs(p[1]): return None
    if abs(p[0]-p[1])<1e-6 or min(abs(p[0]),abs(p[1]))<1e-8: return None
    # residual cubic distinct and coprime
    for pp,Q in ((p[0],Q1),(p[1],Q2)):
        F=N-pp*np.concatenate([D,[0]])
        R=np.roots(F[::-1]); # 9 roots: 6 near Q roots, 3 others
        far=[r for r in R if mindist([r],Pn.polyroots(Q))>1e-3]
        if len(far)!=3 or min(abs(far[i]-far[j]) for i in range(3) for j in range(i))<1e-4: return None
    return p[0],p[1]
if __name__=="__main__":
    res=[]
    for f in glob.glob(sys.argv[1]):
        th,S=pickle.load(open(f,"rb"))
        for z in S:
            g=good(z)
            if g: res.append((z,g))
    # dedupe
    U=[]
    for z,g in res:
        if all(np.linalg.norm(z-w)>1e-6*(1+np.linalg.norm(z)) for w,_ in U): U.append((z,g))
    print(len(res),"good,",len(U),"distinct")
    for z,g in U:
        A,B,Q1,Q2=unpack(z)
        realish=np.max(abs(z.imag))
        print(np.round(g[0],6),np.round(g[1],6),"max|Im z|=%.2e"%realish, "|p1|/|p2|=%.4f"%(abs(g[0])/abs(g[1])))
    pickle.dump(U,open("uniq.pkl","wb"))
