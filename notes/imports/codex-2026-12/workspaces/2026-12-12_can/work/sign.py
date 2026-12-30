from lev import *
for i in range(1200):
 y=np.sort(np.random.randint(-15,16,9))
 if len(set(y))<9:continue
 a=np.isreal(np.roots(hz(y))).sum()
 b=len(lev(y))
 if (a==2 and b==4) or b==2 or b==6:print(y.tolist(),a,b)
