import numpy as np
def hz(y):
 y=y-y.mean(axis=-1,keepdims=True)
 f=np.zeros(y.shape[:-1]+(10,))
 f[...,0]=1
 for i in range(9):
    f[...,1:] -=y[...,i:i+1]*f[...,:-1]
 _,_,A,I,B,J,C,D,E,F=f.T
 v=B-A*A/3
 w=J-2*A*I/3
 k=D-A*A*I/9
 H=E-2*A**4/81+A*A*B/9-A*C/3
 return np.array([-16*v,-8*w,-4*A*v/3,2*k-4*A*w/3,H]).T
for i in range(4):
 y=np.random.normal(size=(10000,9))
 if i==1:y[:,:3]*=0
 if i==2:y=np.random.choice([-1.,1.],size=y.shape)+0.05*y
 if i==3:y=np.random.choice([-1.,1.,0],size=y.shape)+0.2*y
 h=hz(y)
 c=np.array([np.isreal(np.roots(v)).sum() for v in h])
 print(np.unique(c,return_counts=True))
 if not c.all():print(y[c==0][0])
