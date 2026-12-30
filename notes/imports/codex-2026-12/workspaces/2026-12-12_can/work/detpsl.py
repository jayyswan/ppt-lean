from mpsl import *
from flint import nmod_mat,nmod_poly
from random import Random
r=Random(55)
def ran(n=9):return np.array([r.randint(1,R) for _ in range(n)])
def det(q):return int(nmod_mat((q%R).tolist(),R).det())
def poly(ys):
 p=nmod_poly([],R);x=nmod_poly([0,1],R);q=x**0
 for i,y in enumerate(ys):
    p+=q*((int(y)-p(i))/q(i))
    q*=x-i
 return p
Z=[T(k,l) for k,l in combinations([1,2,3,4],2)]
def comb(z,A):return (z@A.reshape((9,-1))).reshape((7,7))%R
def inv(z):
 z=(9*z-z.sum())%R
 m=[0]+[sum(pow(int(v),i,R) for v in z)%R for i in range(1,8)]
 return [m[7],m[5]*m[2]%R,m[3]*m[4]%R,m[3]*m[2]**2%R]+[det(comb(z,A)) for A in Z]
if __name__=='__main__':
 l=[]
 for _ in range(20):
    z=ran()
    l.append(inv(z))
    print(nmod_mat(l,R).rank(),l[-1])
 print(nmod_mat(l,R).nullspace())
 z,w=ran(),ran()
 qs=[poly([det(comb(z+i*w,A)) for i in range(8)]) for A in Z]
 print([q.factor() for q in qs])
