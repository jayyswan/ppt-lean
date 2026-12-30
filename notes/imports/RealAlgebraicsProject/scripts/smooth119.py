# smooth119.py (audit 119): exact check that V_k = {p_1=...=p_k=0} in P^{n-1} is smooth.
# (A) full Jacobian ideal for small n: I = (p_1..p_k, all kxk minors of d(p_i)/dx_j); V(I) affine must be {0}.
# (B) multiplicity-pattern reduction: singular points have m <= k-1 distinct values a_1..a_m with
#     multiplicities c_j >= 1 summing to n; check sum_j c_j a_j^i = 0 (i=1..k) forces a = 0.
import itertools, sys, time
from sympy import symbols, groebner, Matrix, Poly
from sympy.utilities.iterables import ordered_partitions

def affine_is_origin(G, xs):
    # zero-dimensional and only solution 0  <=> each x_i^N in ideal; test via reduce of x_i^N for large N
    if not G.is_zero_dimensional: return False
    for x in xs:
        ok=False
        for N in range(1,40):
            if G.reduce(x**N)[1]==0: ok=True; break
        if not ok: return False
    return True

print("(A) full Jacobian-ideal check")
for n in range(3,7):
    xs=symbols('x1:%d'%(n+1))
    for k in range(1,n):
        t=time.time()
        ps=[sum(x**i for x in xs) for i in range(1,k+1)]
        J=Matrix([[i*x**(i-1) for x in xs] for i in range(1,k+1)])
        minors=[J[:,list(c)].det() for c in itertools.combinations(range(n),k)]
        G=groebner(ps+minors,*xs,order='grevlex')
        print(f"  n={n} k={k}: Sing(V_k) empty: {affine_is_origin(G,xs)}  ({time.time()-t:.1f}s)")
        sys.stdout.flush()

print("(B) multiplicity-pattern check, all n<=16, k<=6 (k<=n-1)")
bad=[]
cnt=0
for n in range(3,17):
    for k in range(1,min(n,7)):
        for m in range(1,k):
            # multisets of multiplicities c_1..c_m >=1 summing to n (order irrelevant)
            for c in set(tuple(sorted(p)) for p in itertools.combinations_with_replacement(range(1,n+1),m) if sum(p)==n):
                a=symbols('a1:%d'%(m+1))
                eqs=[sum(cj*aj**i for cj,aj in zip(c,a)) for i in range(1,k+1)]
                G=groebner(eqs,*a,order='grevlex')
                cnt+=1
                if not affine_is_origin(G,a): bad.append((n,k,c))
print(f"  patterns checked: {cnt}; patterns with a nonzero solution: {bad}")
