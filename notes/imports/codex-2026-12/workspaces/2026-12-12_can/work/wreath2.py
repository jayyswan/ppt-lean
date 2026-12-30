exec(open('work/wreath.py').read().split("T={}")[0])
from itertools import product
def samples(f):
 out={}
 for p in S.primerange(5,500):
    for t in S.Poly(f-x,x,modulus=p).ground_roots():
        d=shape(f-t,p)
        if d not in [(1,8),(1,1,7),(1,3,5),(1,2,3,3),(1,1,1,1,2,3),(1,1,2,5)]: continue
        if d in out: continue
        fnext=[(j,shape(f-j,p)) for j in S.Poly(f-t,x,modulus=p).ground_roots()]
        out[d]=(p,int(t),fnext)
        if (1,8) in out and (1,3,5) in out and (1,1,7) in out and (1,1,2,5) in out:break
    else:continue
    break
 return out
for a in (256,16,32,64,128,512,1024):
 g=x**9-a*x
 print(a,samples(g))
