exec(open('z121.py').read().split('print("pslq test")')[0])
mp.mp.dps=DPS
D=3*53*1069; sD=mp.sqrt(D)
cands={'2':2,'3':3,'1-mu':1-mu,'1+mu':1+mu,'2(1+mu)':2*(1+mu),'1-mu^2':1-mu**2,'53':53,'1069':1069,'(1-mu)/2':(1-mu)/2,'p':p_}
for kk in (1,2):
    u=Ac[1]**kk
    for nm_,d in cands.items():
        sd=mp.sqrt(d); basis=[u,1,sD,sd,sd*sD]
        rel=mp.pslq(basis,maxcoeff=10**(DPS//7),maxsteps=10**6)
        if rel and max(len(str(r)) for r in rel)<DPS//8: print("A1^%d in F(sqrt %s):"%(kk,nm_),[len(str(r)) for r in rel])
print("done")
