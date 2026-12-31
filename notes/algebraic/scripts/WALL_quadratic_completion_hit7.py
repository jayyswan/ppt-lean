# Wall-Quadratic-Completion.md (2026-12-31, Claude Code Opus 5.5). PARI via cypari2.
import sys, os; HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE); from WALL_quadratic_completion_lib import *
import pickle
F=P('x^7-8*x^5+19*x^3-12*x+1')
hits=pickle.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'WALL_quadratic_completion_n7hits.pkl'),'rb'))
nfK=P.nfinit(P.subst(F,'x',y))
def ktype(p): return [(int(q[2]),int(q[3])) for q in P.idealprimedec(nfK,p)]
for h in hits:
    g=P(h[4]); print("c,trip,signs,mu",h[:4]); print(" g =",g)
    fa=P.factor(g)[0]
    for f in fa:
        print("  factor",f," gal",P.polgalois(f) if P.poldegree(f)<=7 else '', "real roots",P.polsturm(f))
        dk=P.nfdisc(f); ram=[int(p) for p in P.factor(abs(dk))[0]]
        print("  ram",ram,[ktype(p) for p in ram])
