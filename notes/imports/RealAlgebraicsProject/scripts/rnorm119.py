import pickle, mpmath as mp
mp.mp.dps=150
P,Q,data=pickle.load(open('rmap119.pkl','rb'))
def roots(c):
    c=list(c)
    while abs(c[-1])<mp.mpf(10)**-120: c.pop()
    return mp.polyroots(c[::-1],maxsteps=400,extraprec=600)
def cluster(rs,tol=mp.mpf(10)**-8):
    cl=[]
    for r in rs:
        for c in cl:
            if abs(c[0]-r)<tol*(1+abs(r)): c.append(r); break
        else: cl.append([r])
    return [(sum(c)/len(c),len(c)) for c in cl]
for name,c in (("mu=oo (Q)",Q),("mu=1 (P-Q)",[a-b for a,b in zip(P,Q)]),("mu=-1 (P+Q)",[a+b for a,b in zip(P,Q)])):
    cl=cluster(roots(c))
    print(name,"degree",len([x for x in c if abs(x)>1e-120])-1)
    for z,mlt in sorted(cl,key=lambda x:-x[1]): print("   mult",mlt,mp.nstr(z,20))
