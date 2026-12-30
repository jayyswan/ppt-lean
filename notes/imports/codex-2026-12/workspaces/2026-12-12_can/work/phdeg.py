import sys
sys.path.insert(0,'outputs')
from check_translation import *
from flint import nmod_mat
from time import time
def mat(coeff,rows,p):
    a,b = columns(coeff,h,r,c)
    mon=monomials(31)
    pos={m:j for j,m in enumerate(mon)}
    pieces = []
    for i,j in pairs:
        F=Poly(a[i]*b[j]-a[j]*b[i],h,r,c,modulus=p)
        wt = weights[i]+weights[j]-1
        terms = [(m,int(v)%p) for m,v in F.terms()]
        base = monomials(31-wt)
        block = np.zeros((len(base),len(mon)),dtype=np.int32)
        for index,(l,m,n) in enumerate(base):
            for (u,v,w),co in terms:
                block[index,pos[(l+u,m+v,n+w)]]=co
        pieces.append(block)
    return np.vstack(pieces)[rows]
p=31
rows=certify()
g=[1,9,13,5,-5,3,12,-1,1]
def sample(t):
 f=[e-t*d for e,d in zip([0]+g,g+[0])]
 return mat(f,rows,p)
def M(X):return nmod_mat((X%p).tolist(),p)
t0=time()
A=sample(0);Y=sample(1);Z=sample(-1)
B=(Y-Z)*16; C=(Y+Z)*16-A
AA=M(A)
print(time()-t0,AA.rank())
i=AA.inv()
D=-i*M(B);E=-i*M(C)
print('inv',time()-t0)
F=nmod_mat([a+b for a,b in zip(D.tolist(),E.tolist())]+np.eye(888,1776,dtype=int).tolist(),p)
print('start',time()-t0)
g=F.charpoly()
print('done',time()-t0)
print('degree',1776-next(i for i in range(1777) if g[i]!=0))
