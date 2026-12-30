# Session 121: explicit Z_S at S = 2/3 in the real, F-rational normal form  X*Bt(X)^2 - l*At(X)^2,
# outer values summing to 1 (roots of l^2 - l + 1/(2(1+mu))), leading constant 1; conjugate model by inversion.
import numpy as np, sys, mpmath as mp, sympy as sp
from fractions import Fraction as Fr
exec(open('rt119.py').read()); exec(open('mp119.py').read())
DPS=int(sys.argv[1]) if len(sys.argv)>1 else 400
mu0=sp.Rational(-543610095445099,37949324534733717)
mp.mp.dps=DPS+40
mu=mp.mpf(mu0.p)/mu0.q; th=float(mp.acos(mu)); m=mp.mpc(mu,mp.sqrt(1-mu**2))
z0=np.load('cover_18.npy')
z=None
for bump in (0,0.2,-0.2):
    try: z=follow(z0,lambda s:(1+bump*np.sin(np.pi*s))*np.exp(1j*(1.4+(th-1.4)*s))); break
    except RuntimeError: pass
zm,ok=refine(z,m,DPS); print("refined",ok)
a=zm[0:4]; b=zm[4:8]; k=zm[11]
# real structure x -> kappa conj(x)
kap=None
for aj in a:
    c=a[0]/mp.conj(aj)
    if all(min(abs(c*mp.conj(u)-v) for u in a)<mp.mpf(10)**(-DPS//2) for v in a): kap=c
print("kappa",mp.nstr(kap,15),abs(kap))
sk=mp.sqrt(kap); sm=mp.sqrt(m); c=2*mp.cos(mp.mpf(th)/2)
khat=k*sk/sm
print("khat imag/real:",mp.nstr(mp.im(khat)/mp.re(khat),5))
khat=mp.re(khat)
lam_scale=sm*c          # l' = lambda/(sqrt(m) c)
ksc=khat/c              # x-scale so that the leading constant is 1
At=sorted([mp.re(ksc*aa/sk) for aa in a]); Bt=sorted([mp.re(ksc*bb/sk) for bb in b])
print("imag parts (max):",mp.nstr(max(abs(mp.im(ksc*u/sk)) for u in list(a)+list(b)),5))
print("roots At:",[mp.nstr(u,12) for u in At]); print("roots Bt:",[mp.nstr(u,12) for u in Bt])
inter=sorted([(u,'a') for u in At]+[(u,'b') for u in Bt])
print("order:",''.join(t for u,t in inter), " all negative:",all(u<0 for u,_ in inter))
def poly(r):
    p=[mp.mpf(1)]
    for rr in r: p=[ (p[i] if i<len(p) else 0) - rr*(p[i-1] if i>=1 else 0) for i in range(len(p)+1)]
    return p  # p[i] = coeff of x^{n-i}
Ac=poly(At); Bc=poly(Bt)
p_=1/(2*(1+mu))
# conjugate model (inv points swapped): roots k'/b, k'/a, k' = p * At(0)^2/Bt(0)^2
A0=Ac[4]; B0=Bc[4]; kp=p_*A0**2/B0**2
Acj=poly([kp/u for u in Bt]); Bcj=poly([kp/u for u in At])
def ratrec(x,lim):
    f=Fr(mp.nstr(x,DPS,strip_zeros=False)).limit_denominator(lim); return f,abs(x-mp.mpf(f.numerator)/f.denominator)
lim=10**(DPS*2//5)
res=[]
for name,P_,Q_ in (("A",Ac,Acj),("B",Bc,Bcj)):
    for i in range(1,5):
        tr,e1=ratrec(P_[i]+Q_[i],lim); nm,e2=ratrec(P_[i]*Q_[i],lim)
        res.append((name,i,tr,nm,e1,e2))
        print(name,i,"trace digits",len(str(tr)),"norm digits",len(str(nm)),"err",mp.nstr(max(e1,e2),3))
# members: real fibre counts on l' < 0 and l' > 0
def member(l):
    N=[mp.mpf(0)]*10; Bsq=[sum(Bc[i]*Bc[j-i] for i in range(max(0,j-4),min(4,j)+1)) for j in range(9)]
    Asq=[sum(Ac[i]*Ac[j-i] for i in range(max(0,j-4),min(4,j)+1)) for j in range(9)]
    F=[Bsq[0]]+[Bsq[j]-l*Asq[j-1] for j in range(1,9)]+[-l*Asq[8]]
    return F
mp.mp.dps=60
for l in (-0.05,-0.3,-1,-3,-20,0.3,3):
    r=mp.polyroots(member(mp.mpf(l)),maxsteps=300,extraprec=200)
    print("l'=",l," real roots:",sum(1 for x in r if abs(mp.im(x))<mp.mpf(10)**-30))
import pickle; pickle.dump(dict(At=[str(u) for u in At],Bt=[str(u) for u in Bt],res=[(r[0],r[1],str(r[2]),str(r[3])) for r in res],th=th),open('z121_%d.pkl'%DPS,'wb'))
mp.mp.dps=DPS+40
print("sign test")
for name,P_,Q_ in (("A",Ac,Acj),("B",Bc,Bcj)):
    for i in range(1,5):
        for sg in (1,-1):
            tr,e1=ratrec(P_[i]+sg*Q_[i],lim); nm,e2=ratrec(sg*P_[i]*Q_[i],lim)
            if max(e1,e2)<mp.mpf(10)**(-DPS//2): print(name,i,"sign",sg,"trace",tr,"norm",nm)
D=sp.factorint(sp.numer(3*(1-mu0**2))*sp.denom(3*(1-mu0**2)))
print("3(1-mu^2) = ",{p:e for p,e in D.items() if e%2})
print("scale-invariant test")
lim2=10**(DPS//4)
inv=[("A2/A1^2",Ac[2]/Ac[1]**2,Acj[2]/Acj[1]**2),("A3/A1^3",Ac[3]/Ac[1]**3,Acj[3]/Acj[1]**3),("A4/A1^4",Ac[4]/Ac[1]**4,Acj[4]/Acj[1]**4),
     ("B1/A1",Bc[1]/Ac[1],Bcj[1]/Acj[1]),("B4/A1^4",Bc[4]/Ac[1]**4,Bcj[4]/Acj[1]**4)]
for nm_,u,v in inv:
    tr,e1=ratrec(u+v,lim2); no,e2=ratrec(u*v,lim2)
    print(nm_,"trace",tr if e1<mp.mpf(10)**(-DPS//2) else "NOT", " norm",no if e2<mp.mpf(10)**(-DPS//2) else "NOT")
print("pslq test")
mp.mp.dps=DPS
for nm_,u,v in (("A1",Ac[1],Acj[1]),("B1",Bc[1],Bcj[1]),("k'",kp,mp.mpf(1))):
    rel=mp.pslq([u,v,1],maxcoeff=10**(DPS//4),maxsteps=10**6)
    print(nm_,rel and [len(str(r)) for r in rel])
sq=mp.sqrt(3*53*1069)
for nm_,u in (("A1",Ac[1]),("B1",Bc[1]),("k'",kp),("A0",A0),("B0",B0)):
    rel=mp.pslq([u,u*sq,1,sq],maxcoeff=10**(DPS//4),maxsteps=10**6)
    print(nm_,"in F?",rel and [len(str(r)) for r in rel])
    rel=mp.pslq([u**2,u**2*sq,1,sq],maxcoeff=10**(DPS//4),maxsteps=10**6)
    print(nm_,"^2 in F?",rel and [len(str(r)) for r in rel])
