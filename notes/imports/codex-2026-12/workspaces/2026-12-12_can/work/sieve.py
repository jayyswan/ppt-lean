from sympy import primerange
import numpy as np
def rem(a,b,p):
 a=a[:]
 t=pow(b[-1],-1,p)
 while len(a)>=len(b):
  v=a.pop()*t%p
  for i in range(1,len(b)):a[-i]=(a[-i]-v*b[-i-1])%p
 while a and a[-1]==0:a.pop()
 return a
def gcd(a,b,p):
 while b:a,b=b,rem(a,b,p)
 return len(a)-1
def allowed(p,t):
 if t==0 or (10**10-9**9*t)%p==0:return True
 f=[t,p-t]+[0]*8+[1]
 def mul(a,b):
  c=[0]*19
  for i,x in enumerate(a):
   if x:
    for j,y in enumerate(b): c[i+j]+=x*y
  for i in range(18,9,-1):
   s=c[i]*t;c[i-10]-=s;c[i-9]+=s
  return [x%p for x in c[:10]]
 a=[0,1];v=[1];k=p
 while k:
  if k%2:v=mul(v,a)
  k//=2;a=mul(a,a)
 def dim(w):
  a=w[:];a[1]=(a[1]-1)%p
  while a and not a[-1]:a.pop()
  return gcd(f,a,p)
 if dim(v)%2:return False
 mat=[[1]+[0]*9]
 for i in range(9):mat.append(mul(mat[-1],v))
 mat=np.array(mat,dtype=np.int64)
 m2=mat@mat%p
 w=np.array(v)
 for i in range(4):
  w=w@m2%p
  if dim(w.tolist())%2:return False
 return True
def table():
 for p in primerange(2,500):
  a=np.array([allowed(p,t) for t in range(p)])
  print(p,sum(a),flush=True)
  yield p,a
def search():
 tables=list(table())
 for b in range(1,24):
  lim=min(3000000000,20000000000//b**2)
  tt=[(p,m[np.arange(p)*pow(b,-9,p)%p] if b%p else np.arange(p)!=0) for p,m in tables]
  step=1;y=np.array([0],dtype=np.int64)
  while step<10**8:
   p,m=tt.pop(0)
   y=(y+step*np.arange(p)[:,None]).ravel()
   y=y[m[y%p]];step*=p
  out=[]
  for st in range(-(lim//step)-1,lim//step+1):
   arr=y+st*step
   arr=arr[(arr<0)|((arr>25*b**9)&(arr<=lim))] if 25*b**9<lim else arr[arr<0]
   arr=arr[arr>=-lim]
   for p,m in tt:
    if not len(arr):break
    arr=arr[m[arr%p]]
   out+=arr.tolist()
  print("results",b,out[:100],flush=True)
if __name__=="__main__": search()
