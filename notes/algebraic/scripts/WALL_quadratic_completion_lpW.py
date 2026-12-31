# Wall-Quadratic-Completion.md §6.3 (2026-12-31, Claude Code Opus 5.5): symmetric bigness LP for the norm-level variety W_{n,m}. Prints t-1 (t>1 => test divisor works).
# Bigness LP for W_{n,m}: s_j^2 = prod_i (Y_i+z_j), Kummer group (Z/2)^m/diag over P(V).
# Base units (Y degree 1). K = beta^*O(delta) - sum eps_F E_F.
from fractions import Fraction as Fr
from scipy.optimize import linprog
def eps(a,b,n,m):
    eta = 1 if (a%2==1 and b!=m) else 0
    return Fr((a-2)*(b-2)-eta,2)
def lp(n,m):
    delta=Fr((n-2)*(m-2)-2,2)
    if delta<=0: return None
    # variables alpha,beta,gam  (degree-normalised: total degree = delta), maximise t
    # order(a,b) = alpha*C(a,2)+beta*C(b,2)+gam*a*b >= t*eps  ; deg = alpha*C(n,2)+beta*C(m,2)+gam*n*m = delta
    # variables x=[alpha,beta,gam,t]; maximise t
    A=[];bb=[]
    for a in range(1,n+1):
        for b in range(1,m+1):
            if (a,b)==(n,m) or (a,b)==(1,1): continue
            e=eps(a,b,n,m)
            if e<=0: continue
            A.append([-a*(a-1)/2,-b*(b-1)/2,-a*b,float(e)]); bb.append(0)
    Aeq=[[n*(n-1)/2,m*(m-1)/2,n*m,0]]; beq=[float(delta)]
    r=linprog([0,0,0,-1],A_ub=A or None,b_ub=bb or None,A_eq=Aeq,b_eq=beq,bounds=[(0,None)]*3+[(0,None)])
    return r.x if r.success else None
for n in [5,7,9,11,15,21,31,51,101]:
    row=[]
    for m in sorted(set([3,4,n-4,n-2,n-1,n+1,2*n])):
        if m<2: continue
        x=lp(n,m)
        row.append((m, None if x is None else float(x[3]-1)))
    print(n,row)
