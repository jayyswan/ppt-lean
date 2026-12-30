from phlift import *
import numpy as np
def mon(d):
 return [(d-2*j-4*k,j,k) for k in range(1+d//4) for j in range(1+(d-4*k)//2)]
def rank(a,p=31):
 m,n=a.shape
 i=0
 for j in range(n):
    rows,=np.nonzero(a[i:,j])
    if len(rows):
        k=rows[0]+i
        a[[i,k]]=a[[k,i]]
        a[i,j:]=(a[i,j:]*pow(int(a[i,j]),-1,p))%p
        rows=rows[1:]+i
        a[rows,j:]=(a[rows,j:]-a[i,j:]*a[rows,j,None])%p
        i+=1
 return i
def mult(pol,d,top):
 mons=mon(d) if top else [m for i in range(d,-1,-1) for m in mon(i)]
 pos={m:j for j,m in enumerate(mons)}
 blocks=[]
 for f in pol:
    wt=max(a+2*b+4*c for a,b,c in f)
    depth=d-wt
    if depth<0:continue
    base=mon(depth) if top else [m for i in range(depth,-1,-1) for m in mon(i)]
    block=np.zeros((len(base),len(mons)),dtype=np.int16)
    for i,(x,y,z) in enumerate(base):
        for (a,b,c),v in f.items():
            j=pos.get((x+a,y+b,z+c))
            if j is not None:block[i,j]=v
    blocks.append(block)
 return np.vstack(blocks)
pol=[{m:int(v)%31 for m,v in Poly(x,h,r,c,modulus=31).terms()} for x in minors(*cols(fc,h))]
for d in range(20,46):
 A=mult(pol,d,True)
 print('top',d,A.shape,A.shape[1]-rank(A),flush=True)
for d in range(24,37,2):
 A=mult(pol,d,False)
 print('full',d,A.shape,A.shape[1]-rank(A),flush=True)
