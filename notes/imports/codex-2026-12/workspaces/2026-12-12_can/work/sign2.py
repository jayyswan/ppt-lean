from lev import *
for i in range(12000):
 y=np.sort(np.random.randint(-14,15,9))
 if len(set(y))<9:continue
 if len(lev(y))<8:continue
 print(y.tolist())
 if i>500:break
