import numpy as np, pickle
exec(open('rt119.py').read())
d=pickle.load(open('perm119.pkl','rb')); keys=d['keys']; found=d['found']; M0=np.exp(1.4j)
def funcs(z):
    a,b,t,k=unpack(z)
    r1=t[0]/t[1]+t[1]/t[0]; r2=t[2]/t[3]+t[3]/t[2]
    return np.array([r1,r2,r1+r2,r1*r2])
u=(M0-1)
for i,kk in enumerate(keys):
    zz=found[kk]; out=[]; ok=True
    for e0,e1 in ((1,1e-1),(1e-1,1e-2),(1e-2,1e-3),(1e-3,1e-4)):
        try: zz=follow(zz,lambda s: 1+u*np.exp(np.log(e0)+(np.log(e1)-np.log(e0))*s))
        except RuntimeError: ok=False; break
        out.append(funcs(zz))
    if ok:
        out=np.array(out); slope=np.log10(np.abs(out[-1])/np.abs(out[-2]))
        print(i,"m->1 slopes:",np.round(slope,3),"  |f|:",np.round(np.abs(out[-1]),2),flush=True)
    else: print(i,"m->1 fail",flush=True)
