import numpy as np
for _ in range(4):
 z=np.sort(np.random.randn(9))
 A=z[:,None]-z
 A=1/(A+np.eye(9))-np.eye(9)
 w=np.linalg.svd(A)[-1][-1]
 w/=sum(w)
 print(w,[round(sum(w**i),5) for i in range(1,9)])
