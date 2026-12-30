import time; T=time.time()
exec(open('z121.py').read().split('def ratrec')[0])
mp.mp.dps=DPS
u=Ac[1]
for deg in (4,8,12,16):
    P_=mp.findpoly(u,deg,maxcoeff=10**(DPS//(deg+1)-15),maxsteps=10**7)
    print(deg,P_ and [len(str(c)) for c in P_],"%.0fs"%(time.time()-T),flush=True)
    if P_: print(P_); break
