# exact PARI verification of every batch solution + elementary Galois certificate
import re,json,subprocess,sys
res=[l for l in open('batch_results.txt') if 'R=' in l]
gp=r'''
cert(f) = {
  my(D=poldisc(f), p7=0, sq=issquare(D));
  if(!polisirreducible(f) || polsturm(f)!=10, return("BAD"));
  forprime(p=3, 5000, if(D%p, my(dg=apply(poldegree, factormod(f,p)[,1]~)); if(vecmax(dg)==7 && #select(t->t%7==0,dg)==1, p7=p; break)));
  [p7, sq]
};
check(file, xv) = {
  read(file);
  my(f=pol, u=Mod(sum(j=1,#basis,xv[j]*basis[j]), pol), chi, Ep, Rp, M, V, c);
  chi = charpoly(u, T);
  Ep = sum(k=0,5, polcoef(chi,2*k,T)*X^k); Rp = sum(k=0,4, polcoef(chi,2*k+1,T)*T^(2*k+1));
  M = matrix(n,n,i,j, polcoef(lift(u^(j-1)), i-1, x)); V = matsolve(M, vectorv(n,i,i==2));
  c = cert(f);
  print1([trace(u), trace(u^3), trace(u^5)], " ", trace(u^2), " ", polisirreducible(chi), " ", polsturm(chi), " ",
    chi==subst(Ep,X,T^2)+Rp, " ", Mod(subst(sum(j=1,n,V[j]*T^(j-1)),T,lift(u)),pol)==Mod(x,pol), " cert=", c, " E=", Ep, " R=", Rp);
  print("");
};
'''
for l in res:
    lab=l.split()[0]; xv=re.search(r'x=(\[.*?\])',l).group(1)
    gp+=f'print1("{lab} "); check("fields/{lab}.txt", {xv});\n'
gp+='quit\n'
out=subprocess.run(['gp','-q','-s','200000000'],input=gp,capture_output=True,text=True,timeout=3000).stdout
open('verify_out.txt','w').write(out); print(out)
