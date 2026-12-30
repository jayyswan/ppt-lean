import pickle
d=pickle.load(open('niel119.pkl','rb')); x,D,comp=d['x'],d['D'],d['comp']
S=[i for i in range(48) if comp[i]==comp[0]]; ix={s:k+1 for k,s in enumerate(S)}
img=lambda p:'['+','.join(str(ix[p[s]]) for s in S)+']'
open('h119.g','w').write('x:=PermList(%s);; D:=PermList(%s);; G:=Group(x,D);;\nPrint(Size(G),"\\n");; Print(IsPrimitive(G,[1..24]),"\\n");; Print(List(AllBlocks(G),Length),"\\n");; Print(StructureDescription(G),"\\n");;\nQUIT;\n'%(img(x),img(D)))
