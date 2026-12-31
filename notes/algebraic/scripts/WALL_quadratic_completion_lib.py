# Wall-Quadratic-Completion.md (2026-12-31, Claude Code Opus 5.5). PARI via cypari2.
import cypari2
P=cypari2.Pari(); P.allocatemem(4*10**9)
x=P('x'); y=P('y'); w=P.varlower('w')   # priority x > y > w
def build(F, g):
    """F,g in x over Q. K=Q(a), F(a)=0. Returns list (nfM [var w], a, z, deg) per irreducible factor of g over K."""
    dg=P.poldegree(g,'x'); den=P.denominator(P.content(g)) if False else 1
    coeffs=[P.polcoeff(g,i,'x') for i in range(int(dg)+1)]
    den=1
    for cc in coeffs: den=P.lcm(den,P.denominator(cc))
    gi=P.subst(g,'x',x/den)*den**dg      # monic integral, root z'=den*z
    Fy=P.subst(F,'x',y)
    nfK=P.nfinit(Fy)
    out=[]
    for h in P.nffactor(nfK,gi)[0]:
        h=P.lift(h)   # poly in x with coeffs in y
        d=P.poldegree(h,'x')
        R=P.rnfequation(nfK,h,1)
        pabs, amod, k = R[0], R[1], R[2]   # pabs in x ; x_abs = x_rel + k*y
        pw=P.subst(pabs,'x',w)
        nfM=P.nfinit([pw,10**5])
        a=P.subst(P.lift(amod),'x',w)
        z=(w-k*a)/den
        out.append((nfM,a,z,d))
    return out
def issq(nf,v):
    v=P.lift(v)
    return len(P.nfroots(nf, x**2-v))>0
def locsq(nf,v,p):
    """list of booleans: v locally square at each prime above p"""
    return [bool(P.nfislocalpower(nf,pr,P.lift(v),2)) for pr in P.idealprimedec(nf,p)]
