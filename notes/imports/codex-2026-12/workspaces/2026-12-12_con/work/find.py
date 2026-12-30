import math
p=55441
def rem(f,g,p):
    f=f[:]
    while len(f)>=len(g):
        t=f[-1]*pow(g[-1],-1,p)%p
        for i in range(1,len(g)+1):f[-i]=(f[-i]-t*g[-i])%p
        while f and f[-1]==0:f.pop()
    return f
def gcd(f,g,p):
    while g:f,g=g,rem(f,g,p)
    return f
def split(f,p,e=1):
    g=[1]
    for i in bin(p**e)[2:]:
        h=[0]*(2*len(g)-1)
        for j,s in enumerate(g):
            for k,t in enumerate(g):h[j+k]+=s*t
        if i=='1':h=[0]+h
        g=rem(h,f,p)
    g+= [0]*max(0,2-len(g))
    g[1]=(g[1]-1)%p
    while g and not g[-1]:g.pop()
    return gcd(f,g,p)
def irreducible(f):
    for l in [2,3,5,7,11,13,17]:
        if len(split(f,l,2))==1:return l
def hunt():
    for u in range(1,p):
        A=-5*pow(u,4,p)%p
        B=4*pow(u,5,p)%p
        for a in range(-8,-65,-1):
            C=(A-3*a*u*u)%p
            D=(B+2*a*u**3)%p
            for b in range(-8,9):
                c=(C-2*b*u)%p
                if c>100 or c<=0:continue
                d=(D+b*u*u+p//2)%p-p//2
                if abs(d)>65 or not d:continue
                f=[d,c,b,a,0,1]
                vals=[(i, i**5+a*i**3*4+b*i**2*8+c*i*16+d*32) for i in range(-20,21)]
                r=[]
                for i,v in vals:
                    if v and (not r or r[-1][1]*v<0):r.append((i,v))
                if len(r)!=6:continue
                l=irreducible(f)
                if not l: continue
                g=[(b+2*a*u+4*u**3)%p,(a+3*u*u)%p,2*u%p,1]
                h=split(g,p)
                if len(h)!=2:continue
                print(f,l,u,g,h,r,flush=True)
                return
if __name__=='__main__':hunt()
