from voi import data,np
def search(i,n):
 f,b,m=data[i]; m=np.array(m); b=np.array(b)
 best=100000
 for j in range(0,(2*n+1)**8//2,100000):
    w=np.arange(j,min(j+100000,(2*n+1)**8//2))[:,None]//((2*n+1)**np.arange(8))%(2*n+1)-n
    z=w@m[:,1:].T
    t=np.rint(z.sum(axis=1)).astype('int64')
    q=np.rint((z*z).sum(axis=1)).astype('int64')
    mask=q-t*t/9<best
    if not mask.any():continue
    w,z,t,q=w[mask],z[mask],t[mask],q[mask]
    c=np.rint((z*z*z).sum(axis=1)).astype('int64')
    r=np.rint(-t/9).astype('int64')
    for h in [0,1,-1,2,-2,3,-3,4,-4,5,-5]:
        a=r+h
        s=t+9*a
        u=c+a*(3*q+a*(3*t+9*a))
        ids,=np.where(s**3==u)
        if len(ids)==0:continue
        v=np.rint(((z[ids]+a[ids,None])**5).sum(axis=1)).astype('int64')
        for k in ids[v==s[ids]**5]:
            nn=int(q[k]+2*t[k]*a[k]+9*a[k]**2+s[k]**2)
            if nn>=best:continue
            best=nn
            print(i,nn,s[k],(w[k]@b[1:]+a[k]*b[0]).tolist(),flush=True)
for i in [3,0,1,2,4,5]:search(i,3)
