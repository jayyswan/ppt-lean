import numpy as np, ast, sys
from itertools import product
data=[ast.literal_eval(l) for l in open('work/pari/voightdata')]
def test(i,n):
 f,b,m=data[i]; m=np.array(m);b=np.array(b)
 for j in range(0,(2*n+1)**8//2,30000):
    w=np.arange(j,min(j+30000,(2*n+1)**8//2))[:,None]//((2*n+1)**np.arange(8))%(2*n+1)-n
    w=w[np.gcd.reduce(w,axis=1)==1]
    z=w@m[:,1:].T
    p=[np.rint((z**k).sum(axis=1)).astype('int64') for k in range(8)]
    r=np.rint(-p[1]/9).astype('int64')
    for h in [0,1,-1,2,-2,3,-3,4,-4,5,-5,6,-6]:
        a=r+h
        s=p[1]+9*a
        u=p[3]+a*(3*p[2]+a*(3*p[1]+9*a))
        v=p[5]+a*(5*p[4]+a*(10*p[3]+a*(10*p[2]+a*(5*p[1]+9*a))))
        t=p[7]+a*(7*p[6]+a*(21*p[5]+a*(35*p[4]+a*(35*p[3]+a*(21*p[2]+a*(7*p[1]+9*a))))))
        y=(s**10-15*s**7*u-175*s*u**3+63*s**5*v+315*s**2*u*v-189*v**2-225*s**3*t+225*u*t)
        ids,=np.where(y==0)
        if len(ids):
            k=ids[0]
            print('E',i,[q[k] for q in (s,u,v,t)],(w[k]@b[1:]+a[k]*b[0]).tolist(),flush=True)
            return
 print('fail',i,n,flush=True)
if __name__=='__main__':
 for i in range(6):test(i,int(sys.argv[1]))
