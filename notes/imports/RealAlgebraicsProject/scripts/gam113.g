# genus of Gamma_12 itself (labelled roots; Z_{K,1} is its twist) and of Gamma_24/(S_2)^12 (labelled blocks, Z_{K,2})
centsize := function(ct) local res,k,cnt; res:=1; for k in Set(ct) do cnt:=Number(ct,x->x=k); res:=res*k^cnt*Factorial(cnt); od; return res; end;
ctype := function(g,n) return SortedList(CycleLengths(g,[1..n])); end;
genusQ := function(H,n) local tab,fix,N,sig,tot,s,e,orb,k,cls;
  tab := List(ConjugacyClasses(H), cls -> [ctype(Representative(cls),n), Size(cls)]);
  fix := function(ct) return centsize(ct)*Sum(Filtered(tab,x->x[1]=ct),x->x[2])/Size(H); end;
  N := Factorial(n)/Size(H); sig := [CycleFromList([1..n]), CycleFromList([1..n-1]), (1,2)]; tot := 0;
  for s in sig do e:=Order(s); orb:=Sum([0..e-1], k->fix(ctype(s^k,n)))/e; tot:=tot+(N-orb); od;
  return [N,(tot-2*N)/2+1]; end;
Print("Gamma_12: ", genusQ(Group(()),12), "\n");
Print("check Gamma_5..8: ", List([5..8], n->genusQ(Group(()),n)[2]), "\n");
H := Group(List([0..11], i -> (2*i+1,2*i+2)));
Print("Gamma_24/(S2)^12: ", genusQ(H,24), "\n");
QUIT;
