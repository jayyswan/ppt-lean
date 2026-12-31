# Wall-Quadratic-Completion.md (2026-12-31, Claude Code Opus 5.5). PARI via cypari2.
import cypari2, itertools, sys
P=cypari2.Pari(); P.allocatemem(4*10**9)
x=P('x'); yv=P('y')
F=P('x^7-8*x^5+19*x^3-12*x+1')
pts=[(P(-2),1),(P(-1),1),(P(0),1),(P(1),1),(P(2),1),(P('9/4'),None),(P('29/25'),None)]
def yval(xv,cp):
    t=P.subst(F,'x',xv)/cp
    return P.sqrtint(P.numerator(t))/P.sqrtint(P.denominator(t))
def resolvent(G):
    # G monic quartic in x (coeffs in y-polmods)
    a=P.polcoeff(G,3,'x'); b=P.polcoeff(G,2,'x'); c=P.polcoeff(G,1,'x'); d=P.polcoeff(G,0,'x')
    t=P('x')
    return t**3 - b*t**2 + (a*c-4*d)*t - a**2*d + 4*b*d - c**2
nfQ=P.nfinit(P('y'))  # unused
stats={'tot':0,'d4':0,'real':0}
hits=[]
cp=1
for c in [1,-1,2,-2,P(1)/2,P(-1)/2,3,-3,5,-5,7,-7]:
  e=P(cp)/P(c)
  if P.issquare(e):
      se=P.sqrtint(P.numerator(e))/P.sqrtint(P.denominator(e)); J1=None
  else:
      sf=P.core(P.numerator(e)*P.denominator(e)); J1=P.nfinit(yv**2-sf)
      # sqrt(e) = y * r
      r=P.sqrtint(P.numerator(e/sf))/P.sqrtint(P.denominator(e/sf))
  for trip in itertools.combinations(range(7),3):
    xs=[pts[i][0] for i in trip]
    ys0=[yval(xx,cp) for xx in xs]
    for signs in [(1,1,1),(1,1,-1),(1,-1,1),(-1,1,1)]:
      ys=[s*v for s,v in zip(signs,ys0)]
      B0=P.polinterpolate(xs,ys)
      Dm=(x-xs[0])*(x-xs[1])*(x-xs[2])
      D=Dm/(2*P(c))
      for q in range(1,13):
        for p in range(-36,37):
          if P.gcd(p,q)!=1: continue
          mu=P(p)/q
          B=B0+mu*D
          qq,rr=P.divrem(F/c-e*B**2,D)
          if rr!=0: print("ERR"); sys.exit()
          A=(qq-D)/2; Q=A+D; g=Q**2-F/c
          stats['tot']+=1
          if P.poldegree(g)!=8: continue
          if P.polsturm(g)!=8: continue
          stats['real']+=1
          ok=False
          if J1 is None:
              G1=A-se*B; G2=A+se*B
              ok = len(P.polrootsmod(resolvent(G1),0) if False else P.nfroots(P.nfinit('y'),P.subst(resolvent(G1),'x',P('x'))) )>0 if False else (len(P.polrootsreal(resolvent(G1)))>0 and len([1 for f in P.factor(resolvent(G1))[0] if P.poldegree(f)==1])>0 and len([1 for f in P.factor(resolvent(G2))[0] if P.poldegree(f)==1])>0)
          else:
              G=A+P.Mod(yv,J1[0])*r*B
              G=P.lift(G)
              R=resolvent(G)
              ok = len(P.nfroots(J1,R))>0
          if ok:
              stats['d4']+=1
              hits.append((str(c),trip,signs,str(mu),str(g)))
              print("HIT",c,trip,signs,mu,flush=True)
print(stats)
import pickle; pickle.dump(hits,open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'WALL_quadratic_completion_n7hits.pkl'),'wb'))
