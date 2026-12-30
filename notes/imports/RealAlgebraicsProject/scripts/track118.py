# Session 118: parameter homotopy G(z) = (1-t) v0 from random z0 (v0 = G(z0)) to G(z) = 0; system of newt118.py
import numpy as np, sys, time, pickle
sys.argv_saved=sys.argv; sys.argv=['x','0','0','0']
exec(open('newt118.py').read().split('import pickle')[0])
sys.argv=sys.argv_saved
from filt118 import good
def track(z0,mval,rng):
    v0=np.array(F(z0,mval),dtype=complex)
    z=z0.copy(); t=0.0; h=0.02
    nst=0
    while t<1:
        nst+=1
        if nst>3000: return None
        h=min(h,1-t)
        # predictor (Euler): J dz/dt = -v0
        Jm=np.array(J(z,mval),dtype=complex)
        try: dzdt=np.linalg.solve(Jm,-v0)
        except Exception: return None
        zp=z+h*dzdt; tn=t+h; ok=False
        for it in range(6):
            f=np.array(F(zp,mval),dtype=complex)-(1-tn)*v0
            Jm=np.array(J(zp,mval),dtype=complex)
            try: d=np.linalg.solve(Jm,-f)
            except Exception: break
            zp=zp+d
            if np.linalg.norm(d)<1e-9*(1+np.linalg.norm(zp)): ok=True;break
        if ok and np.linalg.norm(zp-z)<0.3*(1+np.linalg.norm(z)):
            z=zp;t=tn;h=min(h*1.6,0.1)
        else:
            h/=2
            if h<1e-9: return None
        if np.linalg.norm(z)>1e6: return None
    # polish at t=1
    for it in range(30):
        f=np.array(F(z,mval),dtype=complex); Jm=np.array(J(z,mval),dtype=complex)
        d=np.linalg.lstsq(Jm,-f,rcond=None)[0]; z=z+d
        if np.linalg.norm(d)<1e-14*(1+np.linalg.norm(z)): break
    return z
if __name__=="__main__":
    th=float(sys.argv[1]); n=int(sys.argv[2]); seed=int(sys.argv[3]); mval=np.exp(2j*th)
    rng=np.random.default_rng(seed); out=[]; t0=time.time(); ng=0
    for k in range(n):
        z0=rng.normal(size=len(V))+1j*rng.normal(size=len(V))
        z=track(z0,mval,rng)
        if z is None: continue
        g=good(z)
        if g:
            out.append((z,g)); ng+=1; pickle.dump((th,out),open(f"trk_{seed}.pkl","wb"))
        print(k,ng,round(time.time()-t0,1),flush=True)
        if time.time()-t0>1500: break
    pickle.dump((th,out),open(f"trk_{seed}.pkl","wb"))
    print(k+1,"paths",ng,"good",time.time()-t0)
