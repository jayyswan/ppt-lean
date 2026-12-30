exec(open("work/odd9.py").read().replace("print(","#print("))
import numpy as np
R=S.lambdify(k,C,modules='numpy')
intervals=[]
for a0,b0 in [(-100,-2),(-2,2),(2,100)]:
 last=None
 for i in np.linspace(a0,b0,10001):
    y=R(i)
    if min(y[2],y[4],-y[1],-y[3])<=0:continue
    z=np.roots(y)
    if not np.all(np.isreal(z)) or np.min(z)<=0:continue
    if last is None or i-last>2*(b0-a0)/10000:intervals.append([i])
    last=i
    intervals[-1]=[intervals[-1][0],last]
print(intervals)
