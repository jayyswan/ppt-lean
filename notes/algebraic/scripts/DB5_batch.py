# Usage (from a work directory holding DB5_setup.gp, DB5_mkinput.py, DB5_lmfdb_fields.json and DB5_wk_line (gcc -O3 -o DB5_wk_line DB5_wk_line.c -lm)):
#   python3 DB5_batch.py [labels...]   -> fields/<label>.txt|.in and batch_results.txt
import json,subprocess,os,re,sys
os.makedirs('fields',exist_ok=True)
fields=[]
snap=json.load(open('DB5_lmfdb_fields.json'))  # LMFDB API snapshot 2026-12-17
for g in ('10T45','10T44'):
    for r in snap[g]: fields.append((g,r['label'],r['rd'],r['coeffs']))
only=sys.argv[1:]  # optional labels
SETUP=open('DB5_setup.gp').read()
def run(cmd,inp=None,timeout=None):
    return subprocess.run(cmd,input=inp,capture_output=True,text=True,timeout=timeout)
def poltxt(c): return 'Pol(Vecrev(%s))'%c
out=open('batch_results.txt','a')
for g,lab,rd,c in fields:
    if only and lab not in only: continue
    base='fields/'+lab
    if not os.path.exists(base+'.txt'):
        run(['gp','-q'],SETUP+'\nsetupfield(%s,"%s.txt");\nquit\n'%(poltxt(c),base),timeout=600)
    subprocess.run(['python3','DB5_mkinput.py',base+'.txt',base+'.in'])
    sol=None
    for R in (25,40,55,70):
        ps=[subprocess.Popen(['./DB5_wk_line',base+'.in',str(R),'4',str(w)],stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True) for w in range(4)]
        sols=[]
        for p in ps:
            o,e=p.communicate()
            for line in o.splitlines():
                m=re.search(r"p2=([\d.]+).*x=(.*)",line); sols.append((float(m.group(1)),[int(t) for t in m.group(2).split()]))
        if sols:
            sol=min(sols); break
    if sol is None:
        print(lab,g,rd,'NO SOLUTION up to R=70',flush=True); out.write(f"{lab} {g} {rd:.3f} NONE<=70\n"); out.flush(); continue
    print(lab,g,round(rd,3),'R=',R,'p2=',sol[0],'x=',sol[1],'(%d sols at this R)'%len(sols),flush=True)
    out.write(f"{lab} {g} {rd:.3f} R={R} p2={sol[0]:.0f} x={sol[1]} nsols={len(sols)}\n"); out.flush()
