import sympy as sp, pickle
from fractions import Fraction as Fr
u,v,w,t=sp.symbols('u v w t')
G=sp.sympify(open('Guv.txt').read().replace('^','**'))
F=sp.Poly(G,u,v).homogenize(w).as_expr()
gens=[sp.sympify(g.replace('^','**')) for g in open('adjA.txt').read().split(',')]
A6=[g for g in gens if sp.Poly(g,u,v,w).total_degree()==6]
N=12
def tw_poly(expr):   # expr(u=1, v=-1+t, w) as dict {(i,j): Fraction} for t^i w^j
    P=sp.Poly(sp.expand(expr.subs({u:1,v:-1+t})),t,w)
    return {m:Fr(int(sp.fraction(c)[0]),int(sp.fraction(c)[1])) for m,c in zip(P.monoms(),P.coeffs())}
def mul(a,b):
    r=[Fr(0)]*N
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b[:N-i]): r[i+j]+=x*y
    return r
def evalser(d,W):
    # sum c t^i W^j truncated
    pw=[[Fr(1)]+[Fr(0)]*(N-1)]
    maxj=max(j for (i,j) in d)
    for j in range(maxj): pw.append(mul(pw[-1],W))
    r=[Fr(0)]*N
    for (i,j),c in d.items():
        if i<N:
            for k in range(N-i): r[i+k]+=c*pw[j][k]
    return r
Fd=tw_poly(F); Fwd=tw_poly(sp.diff(F,w))
W=[Fr(0)]*N
for it in range(6):
    num=evalser(Fd,W); den=evalser(Fwd,W)
    # series division num/den
    inv=[Fr(0)]*N; inv[0]=1/den[0]
    for k in range(1,N): inv[k]=-sum(den[j]*inv[k-j] for j in range(1,k+1))*inv[0]
    q=mul(num,inv); W=[W[k]-q[k] for k in range(N)]
print("w(t):",[str(c) for c in W[:7]])
print("check F on branch:",[str(c) for c in evalser(Fd,W)[:N]])
rows=[evalser(tw_poly(g),W)[:5] for g in A6]
M=sp.Matrix([[sp.Rational(c.numerator,c.denominator) for c in r] for r in rows]).T
ns=M.nullspace(); print("pencil dimension:",len(ns))
B=[sp.expand(sum(c*g for c,g in zip(vec,A6))) for vec in ns]
B=[sp.Poly(b,u,v,w) for b in B]
B=[sp.Poly(sp.expand(b.as_expr()*sp.ilcm(*[sp.fraction(c)[1] for c in b.coeffs()])),u,v,w) for b in B]
B=[sp.Poly(sp.expand(b.as_expr()/sp.gcd_list(b.coeffs())),u,v,w) for b in B]
pickle.dump((str(G),[str(b.as_expr()) for b in B]),open('pencil119.pkl','wb'))
for b in B: print(b.as_expr())
