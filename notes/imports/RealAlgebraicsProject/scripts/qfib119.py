# Session 119: a totally real PGammaL(2,8) nonic over Q from the genus-0 family: S0 rational, lambda in C(Q) on the
# totally real interval; fibre polynomial via the Q-rational function g = prod_{E_b}(x - t)/x^2 (normalised by e_1).
import numpy as np, pickle, sys, mpmath as mp, sympy as sp
from fractions import Fraction as Fr
exec(open('rt119.py').read()); exec(open('mp119.py').read())
exec(open('Rfun119.py').read())
S0=sp.Rational(sys.argv[1]); DPS=int(sys.argv[2]) if len(sys.argv)>2 else 80
mu0=sp.nsimplify(R.subs(S,S0)); print("S0 =",S0," mu0 =",mu0)
mp.mp.dps=DPS+20
mu=mp.mpf(sp.Rational(mu0).p)/sp.Rational(mu0).q
th=float(mp.acos(mu)); m=mp.mpc(mu,mp.sqrt(1-mu**2))
d=pickle.load(open('perm119.pkl','rb')); keys=d['keys']; found=d['found']
# track the real cover (index 18 at theta 1.4) to theta0, then refine
z=None
for bump in (0,0.2,-0.2):
    try: z=follow(found[keys[18]],lambda s:(1+bump*np.sin(np.pi*s))*np.exp(1j*(1.4+(th-1.4)*s))); break
    except RuntimeError: pass
zm,ok=refine(z,m,DPS); print("refined:",ok)
a=zm[0:4]; b=zm[4:8]; t=[mp.mpc(1)]+zm[8:11]; k=zm[11]
# check S-value of this cover
s3=mp.sqrt(-3); r1=t[0]/t[1]+t[1]/t[0]; r2=t[2]/t[3]+t[3]/t[2]
Gs,Bs=pickle.load(open('pencil119.pkl','rb'))
u,v,w=sp.symbols('u v w')
B0=sp.lambdify((u,v,w),sp.sympify(Bs[0]),'mpmath'); B1=sp.lambdify((u,v,w),sp.sympify(Bs[1]),'mpmath')
s_=B0(r1+r2,(r1-r2)/s3,1)/B1(r1+r2,(r1-r2)/s3,1); Sv=128*s_/(195*s_+1)
print("S of tracked cover:",mp.nstr(Sv,30))
# conic C: y^2 + 3(H-1)^2 = 6/(mu+1); one rational point from PARI bnfisnorm (argv[3], argv[4] = X, Y), then twist by norm-1 elements
X0=Fr(sys.argv[3]); Y0=Fr(sys.argv[4])
pts=[]
from math import gcd
for p in range(-6,7):
    for q in range(0,7):
        if (p,q)==(0,0) or gcd(abs(p),q)!=1: continue
        # eps=(p+q r)/(p-q r), r^2=-3: eps = ((p^2-3q^2) + 2pq r)/(p^2+3q^2)
        n=p*p+3*q*q; ea=Fr(p*p-3*q*q,n); eb=Fr(2*p*q,n)
        X=X0*ea-3*Y0*eb; Y=X0*eb+Y0*ea
        pts.append(1+Y)
pts=sorted(set(pts),key=lambda h:(abs(h.numerator)+h.denominator))[:int(sys.argv[5]) if len(sys.argv)>5 else 99]
print("rational H on C (first):",[str(x) for x in pts[:5]], len(pts))
def lam_of_H(H):
    hq=lambda L: L/((L-m)*(L-1))*(-(1-m)**2/(1+m))
    # solve hq(L) = H : L*(-(1-m)^2/(1+m)) = H (L-m)(L-1)
    A=H; Bc=-H*(m+1)-(-(1-m)**2/(1+m)); Cc=H*m
    disc=mp.sqrt(Bc**2-4*A*Cc); return [(-Bc+disc)/(2*A),(-Bc-disc)/(2*A)]
sq=mp.sqrt(m)
out=[]
for H in pts:
    for L in lam_of_H(mp.mpf(H.numerator)/H.denominator):
        rr=L/sq
        if abs(mp.im(rr))>mp.mpf(10)**(-DPS//2): print("  not on real circle?",mp.nstr(rr,10)); continue
        # fibre
        P=mp.polyroots if False else None
        # N - L D : k x prod(x-b)^2 - L prod(x-a)^2
        x=sp.symbols('x')
        polyN=[mp.mpc(0)]*10
        Nc=[k]  # build coefficients numerically
        def pmul(p,q):
            r=[mp.mpc(0)]*(len(p)+len(q)-1)
            for i,pi in enumerate(p):
                for j,qj in enumerate(q): r[i+j]+=pi*qj
            return r
        Np=[mp.mpc(0),k]
        for bb in b: Np=pmul(Np,pmul([-bb,1],[-bb,1]))
        Dp=[mp.mpc(1)]
        for aa in a: Dp=pmul(Dp,pmul([-aa,1],[-aa,1]))
        Dp=Dp+[mp.mpc(0)]
        F=[Np[i]-L*Dp[i] for i in range(10)]
        ys=mp.polyroots(F[::-1],maxsteps=500,extraprec=2*DPS)
        nreal=sum(1 for y in ys if abs(mp.im(y/ (zm[8]/abs(zm[8]) if False else 1)))<0)  # placeholder
        g=[(y-t[0])*(y-t[1])*(y-t[2])*(y-t[3])/y**2 for y in ys]
        e=[mp.mpc(1)]
        for gi in g: e=[ (e[i] if i<len(e) else 0) - gi*(e[i-1] if i>=1 else 0) for i in range(len(e)+1)]
        cfac=-e[1]   # e_1 = -sum g
        en=[e[i]/cfac**i for i in range(10)]
        rec=[]; worst=0
        for ei in en:
            f=Fr(mp.nstr(mp.re(ei),DPS,strip_zeros=False)).limit_denominator(10**(DPS*2//5))
            worst=max(worst,abs(ei-mp.mpf(f.numerator)/f.denominator)); rec.append(f)
        if mp.re(rr)>0: continue
        print("H =",H," lambda/sqrt(m) =",mp.nstr(mp.re(rr),12)," worst rational-fit error %s"%mp.nstr(worst,5))
        out.append((str(H),mp.nstr(mp.re(rr),20),[str(f) for f in rec],mp.nstr(worst,5),[mp.nstr(mp.re(ei),DPS) for ei in en],[mp.nstr(mp.im(ei),10) for ei in en]))
pickle.dump(out,open('qfib_%s.pkl'%str(S0).replace('/','_'),'wb'))
for o in out: print(o[0],o[1],o[3]); print("   poly coeffs:",o[2])
