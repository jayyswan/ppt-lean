# pole orders of candidate functions on H' at the cusps (track the 24 covers towards m -> 0 and m -> 1)
import numpy as np, pickle
exec(open('rt119.py').read())
d=pickle.load(open('perm119.pkl','rb')); keys=d['keys']; found=d['found']; M0=np.exp(1.4j)
def funcs(z):
    a,b,t,k=unpack(z)
    r1=t[0]/t[1]+t[1]/t[0]; r2=t[2]/t[3]+t[3]/t[2]
    return np.array([r1,r2,r1+r2,r1*r2])
res={}
for i,kk in enumerate(keys):
    z=found[kk]; vals=[]
    for e in (1e-1,1e-2,1e-3,1e-4):
        try: z=follow(z,lambda s,zz=None,e=e: M0*np.exp(np.log(e)*s) if False else None) if False else z
        except Exception: pass
    # radial path to 0 in log scale
    zz=z; out=[]
    ok=True
    for e0,e1 in ((1,1e-1),(1e-1,1e-2),(1e-2,1e-3),(1e-3,1e-4)):
        try: zz=follow(zz,lambda s: M0*np.exp(np.log(e0)+(np.log(e1)-np.log(e0))*s))
        except RuntimeError: ok=False; break
        out.append(funcs(zz))
    if ok:
        out=np.array(out); slope=np.log10(np.abs(out[-1])/np.abs(out[-2]))
        print(i,"m->0 slopes (log10|f| per decade):",np.round(slope,3),flush=True)
    else: print(i,"m->0 fail",flush=True)
