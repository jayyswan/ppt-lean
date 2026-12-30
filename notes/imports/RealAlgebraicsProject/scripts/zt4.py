import time; T=time.time()
exec(open('z121.py').read().split('def ratrec')[0])
mp.mp.dps=DPS
sq=mp.sqrt(3*53*1069)
print("refine+setup %.0fs"%(time.time()-T))
for nm_,u in (("A1",Ac[1]),("B1",Bc[1])):
    rel=mp.pslq([u,u*sq,1,sq],maxcoeff=10**(DPS//4-20),maxsteps=10**7)
    print(nm_,"in F?",rel and [len(str(r)) for r in rel], "%.0fs"%(time.time()-T))
    if rel: print(rel)
