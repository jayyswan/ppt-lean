# sample the 24-point fibre of H' over mu_j = cos(theta_j) (m_j = e^{i theta_j}), refine to high precision, record r1, r2
import numpy as np, pickle, sys, mpmath as mp
exec(open('rt119.py').read()); exec(open('mp119.py').read())
d=pickle.load(open('perm119.pkl','rb')); keys=d['keys']; found=d['found']; th0=1.4
thetas=[float(x) for x in sys.argv[1].split(',')]; dps=int(sys.argv[2])
out={}
for th in thetas:
    row=[]
    for i,kk in enumerate(keys):
        z=None
        for bump in (0,0.2,-0.2,0.35):
            try: z=follow(found[kk],lambda s:(1+bump*np.sin(np.pi*s))*np.exp(1j*(th0+(th-th0)*s))); break
            except RuntimeError: pass
        with mp.workdps(dps+20):
            m=mp.expj(mp.mpf(th)) if False else mp.exp(mp.mpc(0,1)*mp.mpf(repr(th)))
            zm,ok=refine(z,m,dps)
            t=[mp.mpc(1)]+zm[8:11]
            r1=t[0]/t[1]+t[1]/t[0]; r2=t[2]/t[3]+t[3]/t[2]
        row.append((zm,ok,r1,r2))
        print(th,i,ok,mp.nstr(r1,12),mp.nstr(r2,12),flush=True)
    out[th]=row
    pickle.dump(out,open('samp_%s.pkl'%sys.argv[3],'wb'))
