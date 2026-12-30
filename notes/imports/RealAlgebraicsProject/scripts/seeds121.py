# Session 121: regenerate seeds119.npy from the S118 cover vectors in runs118.log (from118 + newton), as S119 did.
import numpy as np, re
exec(open('rt119.py').read())
M0=np.exp(1.4j); S=[]
for line in open('runs118.log'):
    if line.startswith('cover '):
        c=np.array([complex(w) for w in line.split(':')[1].split()])
        z,ok=newton(from118(c),M0,it=40)
        print(len(S),ok,np.max(np.abs(H(z,M0))),spread(z)); S.append(z)
np.save('seeds119.npy',np.array(S)); print(len(S))
