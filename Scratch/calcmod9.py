def poly_mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c

def poly_sub(a,b):
    n=max(len(a),len(b))
    return [(a[i] if i<len(a) else 0)-(b[i] if i<len(b) else 0) for i in range(n)]

def poly_divmod(a,b):
    a=a[:]
    while len(a)>1 and a[-1]==0: a.pop()
    db=len(b)-1
    q=[0]*max(1,len(a)-db)
    while len(a)-1>=db and not (len(a)==1 and a[0]==0):
        coef=a[-1]//b[-1]
        d=len(a)-1-db
        q[d]=coef
        for i,bi in enumerate(b):
            a[d+i]-=coef*bi
        while len(a)>1 and a[-1]==0: a.pop()
    while len(q)>1 and q[-1]==0: q.pop()
    return q,a

g=[-1,2,0,1] # X^3 +2X -1

def reduce_pow(base,n):
    a=[1]
    b=base[:]
    while n:
        if n&1: a=poly_divmod(poly_mul(a,b),g)[1]
        b=poly_divmod(poly_mul(b,b),g)[1]
        n//=2
    return a+[0]*(3-len(a))

t26=reduce_pow([0,1],26)
print('th26',t26)
diff=poly_sub(t26,[1,6,0])
print('diff',diff)
q,rem=poly_divmod(poly_sub([0]*26+[1], [1,6,0]),g)
print('q theta26 len',len(q),'rem',rem)
print(q)
be=[1,1]
# (1+X)^26 direct expansion
p=[1]
for _ in range(26): p=poly_mul(p,be)
q2,rem2=poly_divmod(poly_sub(p,[7,6,3]),g)
print('q2 len',len(q2),'rem2',rem2)
print(q2)
print('reduced coeffs', t26)
PY
