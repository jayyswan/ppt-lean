exec(open("work/odd9.py").read().replace("print(","#print("))
f=sum(S.limit(z,k,S.oo)*x**(9-2*i) for i,z in enumerate(C))
print(f)
print(S.factor(S.diff(f,x)))
print(S.nroots(f))
print(S.factor(S.discriminant(f-u,x)))
print(S.factor(f-1))
for i in [1,2,3,4]:
 seen={}
 for t0 in S.primerange(11,500):
    fs=S.Poly(16*f-16*i,x,modulus=t0).factor_list()[1]
    if any(v>1 for _,v in fs):continue
    typ=tuple(sorted(g.degree() for g,v in fs))
    if typ in [(9,),(1,1,7),(2,3,4),(1,3,5)]:seen.setdefault(typ,t0)
 print(i,seen)
