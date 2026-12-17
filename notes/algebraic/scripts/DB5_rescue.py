# for fields without a solution: rotate which basis vector is the line direction (b0 <-> b_k), rerun wk_line
import sys,subprocess,re
lab=sys.argv[1]; R=sys.argv[2] if len(sys.argv)>2 else '60'
L=open(f'fields/{lab}.in').read().split('\n')
d,n=map(int,L[0].split()); G=[L[1+i].split() for i in range(d)]; E=[L[1+d+k].split() for k in range(n)]
for k in range(1,d):
    perm=list(range(d)); perm[0],perm[k]=perm[k],perm[0]
    with open(f'fields/{lab}.rot{k}.in','w') as f:
        f.write(f"{d} {n}\n")
        for i in range(d): f.write(' '.join(G[perm[i]][perm[j]] for j in range(d))+'\n')
        for r in E: f.write(' '.join(r[perm[j]] for j in range(d))+'\n')
    ps=[subprocess.Popen(['./DB5_wk_line',f'fields/{lab}.rot{k}.in',R,'4',str(w)],stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True) for w in range(4)]
    sols=[]
    for p in ps:
        o,_=p.communicate()
        for line in o.splitlines():
            m=re.search(r"p2=([\d.]+).*x=(.*)",line); xs=[int(t) for t in m.group(2).split()]
            xo=[0]*d
            for j in range(d): xo[perm[j]]=xs[j]
            sols.append((float(m.group(1)),xo))
    print(lab,'rot',k,'R',R,'nsols',len(sols),flush=True)
    if sols:
        s=min(sols); 
        with open('batch_results.txt','a') as f: f.write(f"{lab} 10T45 rescue rot{k} R={R} p2={s[0]:.0f} x={s[1]} nsols={len(sols)}\n")
        print('FOUND',s,flush=True); break
