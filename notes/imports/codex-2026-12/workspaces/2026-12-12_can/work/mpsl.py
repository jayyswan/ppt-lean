from psl import *
R=1009
root=next(a for a in range(2,R) if pow(a,9,R)==1 and pow(a,3,R)!=1)
def pointch(j,k):
 if j==0:return -1
 if tr(pw(j,6))==0:return 0
 u=2
 def w(i):return pw(u,i)^0
 a=0;b=u
 for m in range(1,10):
    if b==j:return -(pow(root,m*k,R)+pow(root,(-m*k)%9,R))%R
    a,b=b,a^mul(b,u)
def mat(k):
 return (matrix([pointch(j,k) for j in range(8)])*8).astype(int)*pow(8,-1,R)%R
def T(k,l):
 return np.array([np.eye(7,dtype=int)]+[v[:,None]*((mat(k)@mat(l))%R)*v for v in D])%R
if __name__=='__main__':
 print('root',root)
 for k in [1,2,3,4]:
    print(k,[pointch(j,k) for j in range(8)])
    print((mat(k)@mat(k))%R)
