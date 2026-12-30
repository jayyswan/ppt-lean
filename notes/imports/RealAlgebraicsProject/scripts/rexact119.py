import pickle, mpmath as mp
from fractions import Fraction as Fr
mp.mp.dps=150
P,Q,data=pickle.load(open('rmap119.pkl','rb'))
# new coordinate S = 128 s/(195 s + 1)  <=>  s = S/(128 - 195 S)
def subs(c):
    # c(s) with s = S/(128-195S); multiply by (128-195S)^24 -> polynomial in S
    out=[mp.mpc(0)]*25
    for k,a in enumerate(c):
        # S^k (128-195S)^(24-k)
        n=24-k
        for j in range(n+1):
            out[k+j]+=a*mp.binomial(n,j)*mp.mpf(128)**(n-j)*mp.mpf(-195)**j
    return out
Pn=subs(P); Qn=subs(Q)
# trim: Q should have degree 15 now (pole of order 9 at S=oo)
lead=Qn[15]
Pn=[c/lead for c in Pn]; Qn=[c/lead for c in Qn]
print("Qn high coeffs:",[mp.nstr(abs(Qn[k]),3) for k in range(15,25)])
print("Pn high coeffs:",[mp.nstr(abs(Pn[k]),3) for k in range(20,25)])
def rat(x):
    f=Fr(mp.nstr(mp.re(x),120,strip_zeros=False)).limit_denominator(10**45)
    return f, abs(x-mp.mpf(f.numerator)/f.denominator)
RP=[rat(c) for c in Pn]; RQ=[rat(c) for c in Qn[:16]]
print("max err",mp.nstr(max(e for _,e in RP+RQ),5))
print("P:",[str(f) for f,_ in RP]); print("Q:",[str(f) for f,_ in RQ])
pickle.dump(([f for f,_ in RP],[f for f,_ in RQ]),open('Rexact.pkl','wb'))
