# positive control for row99.py: E: w^3 = B(x), g = X0(x) + c w lies in the Bezier x (y = x^3) row (parallel frame x = s)
import numpy as np, pickle, sys
import util99 as U
rng = np.random.default_rng(4)
e = np.zeros((4,4)); e[0,3] = 1; e[:4,0] -= np.array([0.3, -1.1, 0.4, 1.0])
g = np.zeros((4,4)); g[:4,0] = np.array([0.2, 0.7, -0.5, 0.9]); g[0,1] = 1.3
pickle.dump([dict(e=e, g=g, br=np.array([-1.,0.,1.]), counts=[[1,9,1,1]])], open('ctl99.pkl','wb'))
src = open('row99.py').read().replace("open('real99.pkl','rb')", "open('ctl99.pkl','rb')")
src = src.replace("FST = U.fibre(e.astype(complex), g.astype(complex), tstar).real", "FST = np.array([[x, 0.0] for x in np.linspace(-1, 1, 9)])")
src = src.split("if len(sys.argv) > 4 and sys.argv[4] == 'control':")[0]
sys.argv = ['row99.py', '0', '3', '8', 'x', 'parallel']
exec(src)
