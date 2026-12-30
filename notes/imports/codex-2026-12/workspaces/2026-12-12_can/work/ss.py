from sympy import *
t=symbols('t')
q3=t**9-4*t**8-148*t**7+461*t**6+6268*t**5-13296*t**4-81715*t**3+88440*t**2+151202*t+1
psl=t**9-3*t**8-12000*t**7-295072*t**6+27805575*t**5+1157871573*t**4+7683210630*t**3-82305140040*t**2-848281897593*t-1186350537195
def get(f,a):
 F=Poly((t-a)*f,t)
 r=Poly(t**5,t,domain=QQ)
 for j in range(4,-1,-1):r+=Poly((F-r*r).nth(5+j)*t**j/2,t)
 q=r*r-F
 assert q.degree()<=4
 return r,q
def good(q):
 return q.degree()==4 and q.LC()>0 and q.discriminant()!=0 and q.count_roots()==0
if __name__=='__main__':
 for f in [q3,psl,prod(t-j for j in [0,0,2,3,4,5,6,7,8])]:
    for a in range(-350,351):
        r,q=get(f,a)
        if good(q):
            print(a,q.as_expr())
            break
    else: print('none')
