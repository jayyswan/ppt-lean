# many random line directions at small radius: for primitive b, build basis [b | LLL of the projection], run wk_line2
import sys,subprocess,re,random,os
from fractions import Fraction
import mpmath as mp
mp.mp.dps=50
lab=sys.argv[1]; R=sys.argv[2]; ndirs=int(sys.argv[3]); seed=int(sys.argv[4]); par=int(sys.argv[5]) if len(sys.argv)>5 else 4
random.seed(seed)
L=open(f'fields/{lab}.in').read().split('\n')
d,n=map(int,L[0].split()); G=[[int(v) for v in L[1+i].split()] for i in range(d)]; E=[[mp.mpf(v) for v in L[1+d+k].split()] for k in range(n)]
def matmul(A,B): return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def complete(b):
    # integer unimodular U with first column b (b primitive), via Euclid on rows of V with V b = e1
    v=b[:]; V=[[int(i==j) for j in range(d)] for i in range(d)]
    for i in range(d-1,0,-1):
        while v[i]!=0:
            q=v[i-1]//v[i]; v[i-1]-=q*v[i]; V[i-1]=[a-q*c for a,c in zip(V[i-1],V[i])]
            v[i-1],v[i]=v[i],v[i-1]; V[i-1],V[i]=V[i],V[i-1]
    if v[0]==-1: V[0]=[-a for a in V[0]]
    import sympy
    U=sympy.Matrix(V).inv(); U=[[int(U[i,j]) for j in range(d)] for i in range(d)]
    assert [U[i][0] for i in range(d)]==b
    return U
def gp_lll(Gm):
    s='M=%s; print(qflllgram(M));\nquit\n'%('['+';'.join(','.join(str(x) for x in r) for r in Gm)+']')
    o=subprocess.run(['gp','-q'],input=s,capture_output=True,text=True).stdout.strip()
    rows=o.strip('[]').split(';'); return [[int(x) for x in r.split(',')] for r in rows]
jobs=[];found=[]
def launch(k):
    while True:
        b=[random.randint(-2,2) for _ in range(d)]
        from math import gcd
        g=0
        for t in b: g=gcd(g,t)
        if g==1: break
    U=complete(b)
    Gu=matmul(matmul([list(r) for r in zip(*U)],G),U)
    nb=Gu[0][0]
    # projected Gram of columns 1..d-1, scaled by nb to stay integral
    P=[[nb*Gu[i][j]-Gu[i][0]*Gu[0][j] for j in range(1,d)] for i in range(1,d)]
    T=gp_lll(P)   # (d-1)x(d-1) unimodular
    T9=[[int(i==0 and j==0) for j in range(d)] for i in range(d)]
    for i in range(1,d):
        for j in range(1,d): T9[i][j]=T[i-1][j-1]
    U2=matmul(U,T9)
    G2=matmul(matmul([list(r) for r in zip(*U2)],G),U2)
    E2=[[mp.fsum(E[kk][m]*U2[m][j] for m in range(d)) for j in range(d)] for kk in range(n)]
    fn=f'fields/{lab}.dir{seed}_{k}.in'
    with open(fn,'w') as f:
        f.write(f"{d} {n}\n")
        for r in G2: f.write(' '.join(map(str,r))+'\n')
        for r in E2: f.write(' '.join(mp.nstr(v,40) for v in r)+'\n')
    p=subprocess.Popen(['./DB5_wk_line',fn,R,'1','0'],stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
    return (p,U2,fn)
k=0; active=[]
while k<ndirs or active:
    while k<ndirs and len(active)<par: active.append(launch(k)); k+=1
    p,U2,fn=active.pop(0); o,_=p.communicate(); os.remove(fn)
    for line in o.splitlines():
        m=re.search(r"p2=([\d.]+).*x=(.*)",line); xs=[int(t) for t in m.group(2).split()]
        xo=[sum(U2[i][j]*xs[j] for j in range(d)) for i in range(d)]
        found.append((float(m.group(1)),xo)); print('SOL',lab,m.group(1),xo,flush=True)
    if found and '--first' in sys.argv: 
        for p2,_,_ in active: p2.kill()
        break
print('done',lab,'dirs',k,'sols',len(found),flush=True)
if found:
    s=min(found)
    with open('batch_results.txt','a') as f: f.write(f"{lab} 10T45 multidir seed{seed} R={R} p2={s[0]:.0f} x={s[1]} nsols={len(found)}\n")
