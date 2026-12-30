# high-precision refinement of covers in root coordinates (mpmath)
import mpmath as mp
def Hmp(z,m):
    a=z[0:4]; b=z[4:8]; t=[mp.mpc(1)]+list(z[8:11]); k=z[11]
    out=[]
    for tj in t:
        out.append(1/tj+2*sum(1/(tj-bb) for bb in b)-2*sum(1/(tj-aa) for aa in a))
    for tj in t:
        out.append(tj*(-1/tj**2-2*sum(1/(tj-bb)**2 for bb in b)+2*sum(1/(tj-aa)**2 for aa in a)))
    def ph(x):
        r=k*x
        for bb in b: r*=(x-bb)**2
        for aa in a: r/=(x-aa)**2
        return r
    out+= [ph(t[0])/m-1, ph(t[1])/m-1, ph(t[2])-1, ph(t[3])-1]
    return out
def refine(z,m,dps=120,it=40):
    with mp.workdps(dps+20):
        z=[mp.mpc(complex(c)) for c in z]; m=mp.mpc(m) if not isinstance(m,mp.mpc) else m
        for i in range(it):
            f=Hmp(z,m); h=mp.mpf(10)**(-(dps//2+10))
            Jm=mp.matrix(12,12)
            for j in range(12):
                zz=list(z); hj=h*(abs(z[j])+mp.mpf('1e-3')); zz[j]+=hj; fj=Hmp(zz,m)
                for r in range(12): Jm[r,j]=(fj[r]-f[r])/hj
            d=mp.lu_solve(Jm,mp.matrix([-c for c in f]))
            z=[z[j]+d[j] for j in range(12)]
            nd=max(abs(d[j])/(abs(z[j])+mp.mpf('1e-3')) for j in range(12))
            if nd<mp.mpf(10)**(-dps-5): return z,True
            if i>3 and nd<mp.mpf(10)**(-dps//2-15):
                # quadratic convergence from here with FD jacobian at h ~ 10^-(dps/2): one more step
                pass
        return z,nd<mp.mpf(10)**(-dps+5)
