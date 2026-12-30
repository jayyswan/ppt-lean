import pickle, mpmath as mp, sys
mp.mp.dps=150
d=pickle.load(open('samp_A.pkl','rb')); ths=sorted(d)
which=sys.argv[1] if len(sys.argv)>1 else 's1'
def val(r1,r2):
    return {'s1':r1+r2,'r1':r1,'p':r1*r2}[which]
rows=[]
for th in ths:
    vals=[val(r[2],r[3]) for r in d[th]]
    # elementary symmetric functions via polynomial prod(T - v)
    c=[mp.mpc(1)]
    for v in vals:
        c=[ (c[i] if i<len(c) else 0) - v*(c[i-1] if i>=1 else 0) for i in range(len(c)+1)]
    mu=mp.cos(mp.mpf(repr(th)))
    rows.append((mu,c))
n=len(rows); print("samples",n)
print("max |Im| of coefficients:",mp.nstr(max(abs(mp.im(cc)) for _,c in rows for cc in c),5))
# fit each coefficient as polynomial in mu of degree n-1
V=mp.matrix([[mu**j for j in range(n)] for mu,_ in rows])
coef=[]
for k in range(25):
    b=mp.matrix([mp.re(c[k]) for _,c in rows]); x=mp.lu_solve(V,b); coef.append(x)
    print(k,"degree profile log10|a_j|:",[int(mp.log10(abs(x[j])+mp.mpf(10)**-140)) for j in range(n)])
pickle.dump([[x[j] for j in range(n)] for x in coef],open('coef_%s.pkl'%which,'wb'))
