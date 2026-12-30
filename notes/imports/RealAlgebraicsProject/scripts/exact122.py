# Session 122: exact F-rational model of Z_{2/3}: recognise each coefficient of At, Bt as r + s*sqrt(D) (D = 3*53*1069),
# check at a second precision, write a gp file for the exact ramification certificate.
import sys, mpmath as mp, sympy as sp
from fractions import Fraction as Fr
DPS=int(sys.argv[1])
exec(open('z122.py').read().split('print("recognition in F')[0].replace('DPS=int(sys.argv[1]) if len(sys.argv)>1 else 400','DPS=%d'%DPS))
mp.mp.dps=DPS
D=3*53*1069; sq=mp.sqrt(D)
def rec(u,v):
    # u + v = trace, u - v = s*2*sqrt(D) ; u is this model's coefficient, v its conjugate (inversion model)
    lim=10**(DPS//3)
    tr=Fr(mp.nstr(u+v,DPS,strip_zeros=False)).limit_denominator(lim)
    s=Fr(mp.nstr((u-v)/(2*sq),DPS,strip_zeros=False)).limit_denominator(lim)
    err=abs(u-(mp.mpf(tr.numerator)/tr.denominator/2+mp.mpf(s.numerator)/s.denominator*sq))
    return tr/2,s,err
res={}
for nm_,P_,Q_ in (("A",Ac,Acj),("B",Bc,Bcj)):
    for i in range(1,5):
        r,s,e=rec(P_[i],Q_[i]); res[nm_+str(i)]=(r,s)
        print(nm_,i,"r digits",len(str(r)),"s digits",len(str(s)),"err %.2e"%float(e))
import pickle; pickle.dump({k:(str(a),str(b)) for k,(a,b) in res.items()},open('exact122_%d.pkl'%DPS,'wb'))
