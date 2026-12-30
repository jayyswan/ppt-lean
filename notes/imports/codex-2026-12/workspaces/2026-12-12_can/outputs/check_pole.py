"""Exact lower bound on individual-root degree. Needs check_translation.py, python-flint, NumPy, SymPy."""
from check_translation import *
from flint import nmod_mat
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
A=sample(0);Y=sample(1);Z=sample(-1)
B=(Y-Z)*16; C=(Y+Z)*16-A
AA=M(A)
i=AA.inv()
D=-i*M(B);E=-i*M(C)
F=nmod_mat([a+b for a,b in zip(D.tolist(),E.tolist())]+np.eye(888,1776,dtype=int).tolist(),p)
g=F.charpoly()
need(AA.rank()==888)
need(1776-next(j for j in range(1777) if g[j]!=0)==634)
print("Degree 634 mod 31. Generic projective degree at least",9*634-2*1638)
