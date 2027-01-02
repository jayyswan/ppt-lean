"""Numerical check [numerical]: roots x_i of C_n + a C_{n-1} + b satisfy Tr C_k(x) = (Tr x)^k for 1<=k<=n-1, and not at k=n."""
import mpmath as mp
mp.mp.dps=50
def C(j,x):
    a,b=mp.mpf(2),x
    if j==0: return a
    for _ in range(j-1): a,b=b,x*b-a
    return b
def poly(n,a,b):
    # coefficients of C_n + a C_{n-1} + b via sampling-free recurrence on coefficient lists
    P0,P1=[2],[0,1]
    Ps=[P0,P1]
    for j in range(1,n):
        nxt=[0]+Ps[-1]
        for i,c in enumerate(Ps[-2]): nxt[i]-=c
        Ps.append(nxt)
    Cn,Cm=Ps[n],Ps[n-1]
    co=[mp.mpf(c) for c in Cn]
    for i,c in enumerate(Cm): co[i]+=a*c
    co[0]+=b
    return co
for n,a,b in [(7,mp.mpf('0.3'),mp.mpf('0.2')),(11,mp.mpf('-0.41'),mp.mpf('1.3'))]:
    co=poly(n,a,b)
    r=mp.polyroots(co[::-1],maxsteps=200,extraprec=200)
    s1=sum(r)
    print(n,"Tr x=",mp.nstr(s1,12),"-a=",-a)
    print([mp.nstr(abs(sum(C(k,x) for x in r)-s1**k),3) for k in range(1,n+1)])
