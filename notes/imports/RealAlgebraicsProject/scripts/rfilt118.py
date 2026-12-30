import numpy as np, pickle, sys, glob
from numpy.polynomial import polynomial as Pn
def rpolys(z):
    a0,a1,a2,a3,b0,b1,b2,b3,u0,u1,v0,v1=z
    return np.array([a0,a1,a2,a3,1.]),np.array([b0,b1,b2,b3,1.])
def critvals(z):
    A,B=rpolys(z); N=Pn.polymulx(Pn.polymul(B,B)); D=Pn.polymul(A,A)
    Wr=Pn.polysub(Pn.polymul(Pn.polyder(N),D),Pn.polymul(N,Pn.polyder(D)))
    cr=Pn.polyroots(Wr); return Pn.polyval(cr,N)/Pn.polyval(cr,D)
def genuine(z,th,tol=1e-5):
    A,B=rpolys(z)
    if abs(Pn.polyval(0,B))<1e-6: return False
    rA=Pn.polyroots(A); rB=Pn.polyroots(B)
    if min(abs(a-b) for a in rA for b in rB)<1e-6: return False
    if min(abs(rA[i]-rA[j]) for i in range(4) for j in range(i))<1e-6: return False
    cv=critvals(z); e=np.exp(1j*th)
    return np.sum(abs(cv)>1e7)==4 and np.sum(abs(cv)<tol)==4 and np.sum(abs(cv-e)<tol)==4 and np.sum(abs(cv-np.conj(e))<tol)==4
def nreal(z,lam):
    A,B=rpolys(z); N=Pn.polymulx(Pn.polymul(B,B)); D=Pn.polymul(A,A)
    f=N-lam*np.concatenate([D,[0]])
    r=np.roots(f[::-1]); return int(np.sum(abs(r.imag)<1e-7*(1+abs(r))))
if __name__=="__main__":
    U=[]
    for fn in sys.argv[1:]:
        th,out=pickle.load(open(fn,'rb'))
        for z in out:
            if genuine(z,th) and all(np.linalg.norm(z-w)>1e-6*(1+np.linalg.norm(z)) for w in U): U.append(z)
    print(len(U),"distinct genuine real covers at th =",th)
    np.set_printoptions(precision=6,linewidth=160)
    for z in U:
        print(z[:8], " real roots at lam = +-0.5, +-2:", [nreal(z,l) for l in (0.5,2,-0.5,-2)])
    pickle.dump((th,U),open('rgen118.pkl','wb'))
