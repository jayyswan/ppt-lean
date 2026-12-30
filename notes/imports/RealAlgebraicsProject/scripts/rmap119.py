import pickle, mpmath as mp, sympy as sp
mp.mp.dps=150
Gs,Bs=pickle.load(open('pencil119.pkl','rb'))
u,v,w=sp.symbols('u v w')
B0=sp.lambdify((u,v,w),sp.sympify(Bs[0]),'mpmath'); B1=sp.lambdify((u,v,w),sp.sympify(Bs[1]),'mpmath')
d=pickle.load(open('samp_A.pkl','rb')); ths=sorted(d)
s3=mp.sqrt(-3)
data=[]
for th in ths:
    mu=mp.cos(mp.mpf(repr(th)))
    for r in d[th]:
        r1,r2=r[2],r[3]; U=r1+r2; V=(r1-r2)/s3
        data.append((mu,B0(U,V,1)/B1(U,V,1)))
print("sample s values:",[mp.nstr(x[1],8) for x in data[:5]])
print("max |Im s| over all points: (should be nonzero generally)", mp.nstr(max(abs(mp.im(x[1])) for x in data),5))
# fit P(s) - mu Q(s) = 0, deg P = 24, deg Q <= 24
dp,dq=24,24
M=mp.matrix(len(data),dp+dq+2)
for i,(mu,s) in enumerate(data):
    sc=1/max(1,abs(s))**24
    for k in range(dp+1): M[i,k]=s**k*sc
    for k in range(dq+1): M[i,dp+1+k]=-mu*s**k*sc
U_,S_,V_=mp.svd_c(M)
n=dp+dq+2
print("smallest sv:",[mp.nstr(S_[i],5) for i in range(n-4,n)])
vec=[mp.conj(V_[n-1,q]) for q in range(n)]
piv=max(range(n),key=lambda q:abs(vec[q])); vec=[c/vec[piv] for c in vec]
P=vec[:dp+1]; Q=vec[dp+1:]
print("deg P, Q nonzero coeffs:",[k for k in range(dp+1) if abs(P[k])>1e-100],[k for k in range(dq+1) if abs(Q[k])>1e-100])
pickle.dump((P,Q,data),open('rmap119.pkl','wb'))
