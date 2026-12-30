import sympy as s
x,t,u,v,w,l=s.symbols('x t u v w l')
a=list(range(-4,5))
h=[x,t,u,v,w]
y=[None,None,*h[1:],0,0,0]
def tr(j,y):
 return sum(sum(s.binomial(j,2*k)*b**(j-2*k)*z**k for k in range(j//2+1)) for b,z in zip(a,y))
def calc(a,ix):
 y=[0]*9
 for i,z in zip(ix[2:],h[1:]):y[i]=z
 r,j=ix[:2]
 g=-tr(2,y);f=-tr(3,y)/3
 y[r]=(f-a[j]*g)/(a[r]-a[j])
 y[j]=g-y[r]
 def mat(d):
  q=s.Poly(tr(d,y),h[1:]).homogenize(x)
  return s.hessian(q.as_expr(),h)/2
 q=mat(4);p=mat(5)/5
 D=(p-l*q).det().factor()
 print(q,p,D,s.discriminant(D,l))
calc(a,range(6))
