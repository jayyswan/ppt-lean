from flint import nmod_poly as P
from math import comb
from random import Random
p=10007
t=P([0,1],p);one=t**0
def step(f):
    _,f1,f2,f3,f4,f5,f6,f7,f8,_9=z=[sum(f[i]*comb(i,j)*t**(i-j) for i in range(j,10)) for j in range(10)]
    a=f8/3;b=f7/3-a*a
    u=f6-a**3-6*a*b
    v=f5-3*a*a*b-3*b*b-2*a*u
    w=f4-3*a*b*b-(a*a+2*b)*u-a*v
    j=f3-b**3-2*a*b*u-b*v
    k=f2-b*b*u-a*j
    H=f1-b*j
    A=4*w; B=4*w*u-v*v; C=4*w*j-2*v*k; D=4*w*z[0]-k*k
    L=B*B*C*C-4*A*C**3-4*B**3*D-27*A*A*D*D+18*A*B*C*D
    assert L%w==0
    return H,L//w,w
def interp(func,n=400):
    g=0*t
    v=one
    for j in range(n):
        y=func(j)
        g+=v*((y-g(j))/v(j))
        v*=t-j
    return g
def show(f):
    print([x.degree() for x in step(f)],flush=True)
    for kind in range(3):
        def ff(j):
            if kind==0:return [e+j*d for e,d in zip(f,q+[0])]
            if kind==1:return [e-j*d for e,d in zip([0]+q,q+[0])]
            co=[int(e) for e in sum(f[i]*t**i*(1+t*j)**(9-i) for i in range(10))]
            if len(co)!=10:raise ValueError()
            return [(a*pow(co[9],-1,p))%p for a in co]
        for k in [1,2]:
            def fun(j):
                Z=step(ff(j))
                return Z[0].resultant(Z[k])
            if kind<2:
                g=interp(fun,300)
                print(kind,k,g.degree(),[(a.degree(),b) for a,b in g.factor()[1]],flush=True)
            else:
                for d in range(1,90):
                    co=lambda j:sum(f[i]*t**(9-i) for i in range(10))(j)
                    g=interp(lambda j:fun(j)*co(j)**d,55)
                    if g.degree()<54:print('proj',k,d,g.degree());break
rng=Random(50)
f=[rng.randrange(p) for _ in range(9)]+[1]
q=[rng.randrange(p) for _ in range(8)]+[1]
show(f)
