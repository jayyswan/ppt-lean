import numpy as np, sys
exec(open('tr81.py').read().split("\ndef main")[0])
r=int(sys.argv[1]); seed=int(sys.argv[2])
rng=np.random.default_rng(seed); T,Bz=model(r)
for trial in range(5):
    C=np.linalg.qr(rng.normal(size=(8,3)))[0]; P=(Bz@C).T
    w1,ok1=solve_section(P,T,rng); w2,ok2=solve_section(P,T,rng)
    if not(ok1 and ok2): print('fail'); continue
    # same set?
    D=np.abs(w1[:,None,:]-w2[None,:,:]).max(2)
    match=np.all(D.min(1)<1e-6)
    z=w1@T.T
    p=lambda k: np.sum(z**k,1)
    res=np.abs(6*p(4)-p(2)**2)/np.abs(z).max(1)**4 + np.abs(18*p(5)-5*p(2)*p(3))/np.abs(z).max(1)**5
    tr=np.abs(p(1))/np.abs(z).max(1)
    m,_=count_real(w1)
    # real points: express in plane coordinates and check reality
    print(trial,'match',match,'maxres %.1e'%res.max(),'trace %.1e'%tr.max(),'real',m)
