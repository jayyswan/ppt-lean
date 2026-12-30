def path(k,free=4,limit=20000):
 c=[0]+[1]*k
 b=0
 for j in range(limit):
  d=len(c)-1
  b=max(b,sum((i+1)*a for i,a in enumerate(c)))
  if d<=1:return j,len(str(b)),b if b.bit_length()<90 else None
  t=c[:]
  t[d]-=1
  for i in range(d-1,0,-1): t[i]+=t[i+1]
  if d>free:
   for i in range(1,d-1):t[i]+=1
  if t[-1]==0:t.pop()
  c=t
 return '>',limit
for i in range(2,10):print(i,path(i,4),path(i,8))
