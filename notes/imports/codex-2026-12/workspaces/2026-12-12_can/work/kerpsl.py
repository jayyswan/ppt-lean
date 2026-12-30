from detpsl import *
for A in Z:
 z,w=ran(7),ran(7)
 def ker(x):
    B=(A@x)%R
    return [det(np.delete(B[:8],i,axis=0)) for i in range(8)]
 L=[ker(z+j*w) for j in range(8)]
 p=[poly(a) for a in zip(*L)]
 g=p[0]
 for h in p:g=g.gcd(h)
 print('gcd',g)
 q=A@z
 print(nmod_mat((q%R).tolist(),R).rank())
