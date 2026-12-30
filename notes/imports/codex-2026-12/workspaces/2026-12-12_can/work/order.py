from ss import *
def test(p):
 r,q=get(t**9,1)
 R=Poly((256*r).as_expr(),t,modulus=p)
 Q=Poly((65536*q).as_expr(),t,modulus=p)
 from flint import nmod_poly as np,nmod_mat
 def ser(i):
    w=np([int(Q.nth(j)) for j in range(5)],p)(np([i,1],p))
    y=np([int(R.eval(i))],p)
    for j in range(1,16):y+=np([0]*j+[int((w-y*y)[j]/(2*y[0]))],p)
    return y
 h=ser(0)
 k=ser(1)
 # function (a+b*y)/(t-1)^m
 for m in range(1,16):
    A=[]
    for j in range(m+1):
        u=np([0]*j+[1],p)
        A.append([int(u[i]) for i in range(m)]+[int(u(np([1,1],p))[i]) for i in range(m)])
    for j in range(m-1):
        u=np([0]*j+[1],p)
        A.append([int((u*h)[i]) for i in range(m)]+[int((-u(np([1,1],p))*k)[i]) for i in range(m)])
    if nmod_mat(A,p).rank()<2*m:return m
for p in [11,13,17,19,23,29,31,37,41]:print(p,test(p))
