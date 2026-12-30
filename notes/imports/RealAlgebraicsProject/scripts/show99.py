import numpy as np, pickle, util99 as U
R = pickle.load(open('real99.pkl','rb')); r = R[0]
e = r['e']; g = r['g']
fmt = lambda P: ' + '.join('(%.10f)x^%d w^%d' % (P[i,j], i, j) for (i,j) in U.MON if abs(P[i,j]) > 1e-13)
print('branch points', r['br'], 'real counts', r['counts'])
print('e =', fmt(e)); print('g =', fmt(g))
F = U.fibre(e.astype(complex), g.astype(complex), -1.0)
print('fibre over t = -1: max |imag| =', np.max(abs(F.imag)))
xs = np.sort(F[:,0].real); print('x-coordinates:', np.round(xs, 8))
print('monic fibre polynomial in x (coefficients, high->low):', np.round(np.poly(xs), 8))
