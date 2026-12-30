from psl import *
def jmat(x):
 v=D@x
 J=np.zeros((9,9))
 J[0,1:]=v
 J[1:,0]=-v
 for i in range(8):
    for j in range(8):
        if i!=j:J[i+1,j+1]=D[pw(i^j,6)]@M@(D[i]*x)
 return J
for x in (np.arange(1,8),np.eye(7)[0]):
 J=jmat(x)
 print(J)
 print(np.round(J@J.T,3))
 print(np.linalg.eigvalsh(J**2))
 print((J**3).sum(1),np.array(cov(x))*48)
