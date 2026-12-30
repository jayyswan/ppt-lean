from lev import *
import scipy.optimize as so
def loss(x,details=False):
    y=np.sort(np.r_[0.,x,1.])
    y=(y-y.mean())/y.std()
    z,q,(a,b)=lv(y)
    if details:return y,z,q,(a,b)
    if len(q)<8:return 1e3
    return np.log(1e-20+np.max(np.min(abs((np.array(q)-(a+b)*.5)/(b-a+1e-15)).reshape(4,2),axis=1)))
best=1e6
for i in range(1):
 q=np.array([-147682641,-108064558,-96573958,-29914872,-19171619,57167812,68995469,134916167,140328199]);x=((q-q[0])/(q[-1]-q[0]))[1:-1]
 s=loss(x)
 if s>=best:continue
 print(s,loss(x,True),flush=True)
 best=s
 r=so.minimize(loss,x,method='Nelder-Mead', options=dict(maxiter=4000))
 best=min(r.fun,best)
 print('new',r.fun,loss(r.x,True),flush=True)
 if best<-.7:break
