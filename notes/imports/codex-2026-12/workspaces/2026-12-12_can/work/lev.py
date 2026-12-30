exec(open('work/h4.py').read().split('for i in range(4)')[0])
def lev(y):
 y=y-y.mean()
 _,_,A,I,B,J,C,D,E,F=np.poly(y)
 H=hz(y)
 v=B-A*A/3; w=J-2*A*I/3; k=D-A*A*I/9
 j= C-A**3/27-v*A/3
 # f(t)=U**3+I U**2+j U +F+v*t*U+w*t**2+k*t+H0*t
 # set S=t**2-2h*t; t**2=S+2h*t, t*U= S**2 +4h*S*t+4h*h*t**2+A/3*t**2
 # S*t=U-2h*S-(4h*h+A/3)*t 
 # t*U= S**2+4h*U+(-4h*h+A/3)*S-2h*(4h*h+A/3)*t
 # U*S=t**5-2h*t**4+A/3*t*S
 # use shifted variable s=t-h, b=3h*h+A/3, X=U(t)-U(h)=s**3+3h*s**2+b*s
 def gen(h):
    r=np.poly(y-h)[::-1]
    b=3*h*h+A/3; a=3*h
    u=r[6]-a**3-6*a*b
    w=r[4]-3*a*b*b-(a*a+2*b)*u-a*v
    j=r[3]-b**3-2*a*b*u-b*v
    k=r[2]-b*b*u-a*j
    if abs(w)<1e-11:return
    co=[1,u-v*v/(4*w),j-2*v*k/(4*w),r[0]-k*k/(4*w)]
    for x in np.roots(np.polyder(co)):
        if np.isreal(x):yield np.polyval(co,x.real)
 return [b for h in np.roots(H) if np.isreal(h) for b in gen(h.real)]
def lv(y):
 c=np.poly(y)
 x=np.sort(np.roots(np.polyder(c)))
 v=np.polyval(c,x)
 a,b=max(v[1::2]),min(v[::2])
 q=lev(y)
 return [v for v in q if a<v<b],q,(a,b)
if __name__=='__main__':
 best=-1
 for j in range(4000):
    y=np.sort(np.random.normal(size=9));y/=y.std()
    z,q,ab=lv(y)
    if len(z)>best:
        best=len(z);print(best,y,z,q,ab,flush=True)
