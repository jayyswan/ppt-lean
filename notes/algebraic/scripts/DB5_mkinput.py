# convert gp output (gram, emb) to plain input for the C search
import re,sys
src,dst=sys.argv[1],sys.argv[2]
txt=open(src).read()
def mat(name):
    m=re.search(name+r'=\[(.*?)\]\n',txt,re.S).group(1)
    return [r.split(',') for r in m.split(';')]
G=mat('gram');E=mat('emb')
with open(dst,'w') as f:
    f.write(f"{len(G)} {len(E)}\n")
    for r in G: f.write(' '.join(x.strip() for x in r)+'\n')
    for r in E: f.write(' '.join(x.strip()[:40] for x in r)+'\n')
