from phlift import *
w=symbols('w')
for F in [[0]*8+[-1,1],[0]*8+[1,0]]:
 a,b=cols(F,h)
 G=groebner([x-w*y for x,y in zip(a,b)],h,r,c,w,order='grevlex',modulus=31)
 print(len(G));print(G,flush=True)
