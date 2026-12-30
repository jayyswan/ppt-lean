# implicit equation G(r1, r2) = 0 of H' in the coordinates r1 = t1/t2 + t2/t1, r2 = t3/t4 + t4/t3 (bidegree (a,b))
import pickle, mpmath as mp, sys
mp.mp.dps=150
d=pickle.load(open('samp_A.pkl','rb'))
pts=[(r[2],r[3]) for th in sorted(d) for r in d[th]]
a,b=int(sys.argv[1]),int(sys.argv[2])
mons=[(i,j) for i in range(a+1) for j in range(b+1)]
# scale to keep entries moderate
M=mp.matrix(len(pts),len(mons))
for p,(x,y) in enumerate(pts):
    sc=1/max(1,abs(x))**a/max(1,abs(y))**b
    for q,(i,j) in enumerate(mons): M[p,q]=x**i*y**j*sc
U,S,V=mp.svd_c(M)
sv=[S[i] for i in range(len(mons))]
print("smallest singular values:",[mp.nstr(s,5) for s in sv[-4:]], "largest", mp.nstr(sv[0],5))
v=V.H.column(len(mons)-1) if False else [mp.conj(V[len(mons)-1,q]) for q in range(len(mons))]
# normalise by the coefficient of largest monomial present
piv=max(range(len(mons)),key=lambda q:abs(v[q])); v=[c/v[piv] for c in v]
pickle.dump((mons,v),open('G_%d_%d.pkl'%(a,b),'wb'))
for q in range(len(mons)):
    if abs(v[q])>mp.mpf(10)**-100: print(mons[q],mp.nstr(v[q],30))
