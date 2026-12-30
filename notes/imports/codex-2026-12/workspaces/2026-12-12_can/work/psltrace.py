from detpsl import *
from itertools import product
def vals(z):
    u=np.array([comb(z,A) for A in Z])
    J=[(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
    def get(i,j):
        return u[J.index((i,j))] if i<j else u[J.index((j,i))].T
    def tr(v):
        a=np.eye(7,dtype=int)
        for i,j in zip(v,v[1:]+v[:1]):a=(a@get(i,j))%R
        return int(a.trace())%R
    def mo(n):return sum(pow(int(x),n,R) for x in z)%R
    return [[mo(4),mo(2)**2%R]+[tr(v) for v in w[0]],[mo(5),mo(2)*mo(3)%R]+[tr(v) for v in w[1]]]
def gen(n):
    return [v for v in product(range(1,5),repeat=n) if all(x!=y for x,y in zip(v,v[1:]+v[:1])) and v==min(u[i:]+u[:i] for u in [v,v[::-1]] for i in range(n))]
w=[gen(4),gen(5)]
L=[]
for _ in range(16):
    z=ran();z=(9*z-z.sum())%R
    L.append(vals(z))
for i in range(2):
    M=nmod_mat([a[i] for a in L],R)
    print('rank',M.rank())
    A=np.array(M.tolist()).astype(int)
    for j,v in enumerate(w[i]):
        N=nmod_mat(A[:,[0,1,j+2]].tolist(),R)
        if N.rank()==2:print(v,N.nullspace()[0][0,0],N.nullspace()[0][1,0])
