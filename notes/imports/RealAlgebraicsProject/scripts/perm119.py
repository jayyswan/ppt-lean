import numpy as np, pickle, time
exec(open('orb119.py').read().split('S=list')[0].replace('import time; T0=time.time()',''))
d=pickle.load(open('fib119.pkl','rb')); found=d['found']; keys=list(found); print(len(keys))
K={k:i for i,k in enumerate(keys)}
px=[None]*len(keys); py=[None]*len(keys)
for i,k in enumerate(keys):
    for name,L,arr in (("x",loop0,px),("y",loop1,py)):
        try: w=L(found[k]); kw=key(w); arr[i]=K.get(kw,'NEW')
        except RuntimeError as e: arr[i]='FAIL'
    print(i,px[i],py[i],flush=True)
pickle.dump(dict(keys=keys,found=found,px=px,py=py),open('perm119.pkl','wb'))
