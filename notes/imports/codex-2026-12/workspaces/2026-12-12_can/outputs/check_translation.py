"""Verify a simple determinantal equation for the translated offset family.
Requires NumPy and SymPy. All rank calculations are exact modulo 31.
"""
from math import comb
from itertools import combinations
from sympy import Poly, symbols
import numpy as np

h,r,c,t = symbols("h r c t")
coeff = [4077,-53271,-18095,113892,3899,-29942,-839,1996,90,1]
pairs = list(combinations(range(5),2))
weights = [5,7,9,10,8]


def need(ok):
    if not ok:
        raise ArithmeticError("translation certificate failed")


def columns(fc,H,R,C):
    u = [sum(fc[i]*comb(i,j)*H**(i-j) for i in range(j,10)) for j in range(10)]
    def rel(a):
        E,D,V,B,A = a[1::2]
        def e(j):
            return sum(a[2*i]*comb(i,j)*(-R)**(i-j) for i in range(j,6))
        return [V-4*A*C+6*A*R**2+B*R, D-4*A*C*R+8*A*R**3-3*B*C+5*B*R**2,
                E-3*A*(C*C-R**4)-3*B*R*(C-R*R),
                e(0)-C*C*e(4),e(1)-C*(e(3)+3*C*e(5))]
    return rel([0]+u),rel(u+[0])


def monomials(d):
    return [(i-2*j-4*k,j,k) for i in range(d,-1,-1)
            for k in range(i//4+1) for j in range((i-4*k)//2+1)]


def pivot_rows(a):
    # Only row swaps and subtraction of a multiple of the pivot row.
    # Before a multiply all entries are in 0,...,30, so int16 suffices.
    m,n = a.shape
    ids = np.arange(m)
    for j in range(n):
        nz, = np.nonzero(a[j:,j])
        need(len(nz)>0)
        k = nz[0]+j
        a[j:k+1] = np.roll(a[j:k+1],1,axis=0)
        ids[j:k+1] = np.roll(ids[j:k+1],1)
        a[j,j:] = (a[j,j:]*pow(int(a[j,j]),-1,31))%31
        rows = nz[1:]+j
        a[rows,j:] = (a[rows,j:]-a[j,j:]*a[rows,j,None])%31
    return ids[:n].tolist()


def certify():
    f = sum(e*t**i for i,e in enumerate(coeff))
    df = Poly(9*t*f-t*t*f.diff(t)-coeff[8]*f,t)
    need(df.degree()<=8)
    a,b = columns(coeff,h,r,c)
    x,y = columns(coeff,0,1,10)
    dx,dy = columns([int(df.nth(i)) for i in range(10)],0,1,10)
    need(not any(x) and any(int(el)%31 for el in y))
    mon = monomials(31)
    pos = {m:j for j,m in enumerate(mon)}
    need(mon[-1]==(0,0,0))
    pieces = []
    deriv = []
    rw = []
    for i,j in pairs:
        F = Poly(a[i]*b[j]-a[j]*b[i],h,r,c,modulus=31)
        wt = weights[i]+weights[j]-1
        terms = [(m,int(v)%31) for m,v in F.terms()]
        need(max(u+2*v+4*w for (u,v,w),co in terms)==wt)
        base = monomials(31-wt)
        block = np.zeros((len(base),len(mon)),dtype=np.int16)
        dF = dx[i]*y[j]+x[i]*dy[j]-dx[j]*y[i]-x[j]*dy[i]
        for index,(l,m,n) in enumerate(base):
            for (u,v,w),co in terms:
                block[index,pos[(l+u,m+v,n+w)]]=co
            deriv.append(0 if l else int(dF)*10**n%31)
            rw.append(wt+l+2*m+4*n)
        pieces.append(block)
    mat = np.vstack(pieces)
    need(mat.shape==(1801,888))
    # Highest-weight forms span all polynomials of weight 20.
    # These include pure powers of each of the three variables.
    top = mat[np.array(rw)==20][:,[u+2*v+4*w==20 for u,v,w in mon]]
    need(top.shape==(52,36))
    pivot_rows(top)
    ev = np.array([0 if i else 10**k%31 for i,j,k in mon],dtype=np.int64)
    need(not np.any((mat@ev)%31))
    mat[:,-1] = deriv
    order = sorted(range(len(rw)), key=lambda i:rw[i])
    rows = [order[i] for i in pivot_rows(mat[order])]
    bound = sum(rw[i] for i in rows)-sum(i+2*j+4*k for i,j,k in mon)
    need(bound==1638)
    print("888 pivot rows. Simple transverse zero verified. Weight",bound)
    return rows


if __name__=="__main__":
    certify()

