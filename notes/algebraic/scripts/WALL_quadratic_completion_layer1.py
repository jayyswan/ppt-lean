# Wall-Quadratic-Completion.md (2026-12-31, Claude Code Opus 5.5). PARI via cypari2.
import cypari2; P=cypari2.Pari(); P.allocatemem(2*10**9)
x=P('x'); y=P('y')
F=P('x^7-8*x^5+19*x^3-12*x+1')
import random
random.seed(1)
def check(c,cp,Bp,R,mu):
    e=P(cp)/P(c); kappa=P(1)/(2*P(c))
    D=kappa*(F-cp*Bp**2)
    B=Bp*R+mu*D
    qq,rr=P.divrem(F*R**2/c-e*B**2,D); assert rr==0
    A=(qq-D)/2; Q=A+D; g=Q**2-F*R**2/c
    assert g==A**2-e*B**2 and P.poldegree(g)==16 and P.polcoeff(g,16)==1
    # identity checks in K(sqrt e): build field with a and s=sqrt(e)
    sf=P.core(P.numerator(e)*P.denominator(e)); r=P.sqrtint(P.numerator(e/sf))/P.sqrtint(P.denominator(e/sf))
    pol=P.polcompositum(P.subst(F,'x',y), y**2-sf,1)[0]   # [pol, a, s, k]
    comp=P.polcompositum(P.subst(F,'x',y), y**2-sf,1)[0]
    pabs=comp[0]; a=P.lift(comp[1]); s=P.lift(comp[2])*r
    nf=P.nfinit([pabs,10**4])
    Ga=P.lift(P.Mod(P.subst(A,'x',a)+s*P.subst(B,'x',a),pabs))
    target=2*kappa*cp
    rat=P.lift(P.Mod(Ga/target,pabs))
    sq=len(P.nfroots(nf,x**2-rat))>0
    # also f(z)=c(Q/R)^2 identity as polynomials: F*R^2 = c(Q^2-g)
    ident = (F*R**2 == P(c)*(Q**2-g))
    return sq, ident
for trial in range(4):
    c=random.choice([1,-1,2,-2,3]); cp=random.choice([1,2,-1,5,-7])
    Bp=sum(P(random.randint(-3,3))*x**i for i in range(4))
    R=x**4+sum(P(random.randint(-3,3))*x**i for i in range(4))
    mu=P(random.randint(-5,5))/random.randint(1,4)
    print(c,cp,Bp,R,mu, check(c,cp,Bp,R,mu))
