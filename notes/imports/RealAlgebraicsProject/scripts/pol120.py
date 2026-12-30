import numpy as np, mpmath as mp
exec(open('ident120.py').read().split("if __name__")[0])
mp.mp.dps=60
S=np.load('dbg3.npy'); al=mp.mpf('0.7')
def Fm(v):
    A=list(v[0:4])+[1]; B=list(v[4:8])+[1]
    Q=[v[8]+1j*v[9],v[10]+1j*v[11],1]; C=[v[12]+1j*v[13],v[14]+1j*v[15],v[16]+1j*v[17],1]; w=v[18]+1j*v[19]
    def mul(p,q):
        r=[mp.mpc(0)]*(len(p)+len(q)-1)
        for i,x in enumerate(p):
            for j,y in enumerate(q): r[i+j]+=x*y
        return r
    e=mp.expj(al)
    L=[mp.mpc(0)]+mul(B,B); AA=mul(A,A)
    L=[L[i]-(e*AA[i] if i<len(AA) else 0) for i in range(len(L))]
    R=mul(mul(mul(Q,Q),Q),C)
    d=[L[i]-R[i] for i in range(9)]+[(Q[1]**2-4*Q[0])*w-1]
    return [mp.re(x) for x in d]+[mp.im(x) for x in d]
for v0 in S:
    if realcount(v0,-1)!=9: continue
    v=[mp.mpf(float(x)) for x in v0]
    for it in range(25):
        f=Fm(v); h=mp.mpf(10)**-30
        J=mp.matrix(20,20)
        for j in range(20):
            vv=list(v); vv[j]+=h; fj=Fm(vv)
            for r in range(20): J[r,j]=(fj[r]-f[r])/h
        try: d=mp.lu_solve(J,mp.matrix([-x for x in f]))
        except ZeroDivisionError: print("singular J"); break
        v=[v[j]+d[j] for j in range(20)]
        nd=max(abs(d[j]) for j in range(20)); print(it, mp.nstr(nd,3), mp.nstr(max(abs(x) for x in Fm(v)),3))
        if nd<mp.mpf(10)**-45: break
    print("final v[0:8]",[mp.nstr(x,12) for x in v[0:8]],"Im t:",mp.nstr(v[9],6),"\n")
