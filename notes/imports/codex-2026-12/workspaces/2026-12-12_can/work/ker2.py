from detpsl import *
def kernel(z,A):
    m=nmod_mat((A@z%R).T.tolist(),R)
    U,k=m.nullspace()
    x=np.array(U.tolist()).astype(int)[:,1 if int(U[0,0])==1 and len(set(map(int,[U[j,0] for j in range(9)])))==1 else 0]
    x=(9*x-x.sum())%R
    return x
for _ in range(3):
 a=ran(7)
 v=kernel(a,Z[0]);print(v)
 for i in range(6):
    m=comb(v,Z[i])
    print(i,nmod_mat(m.tolist(),R).rank(),m@a%R,m.T@a%R)
