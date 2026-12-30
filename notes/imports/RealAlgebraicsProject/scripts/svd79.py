# svd79.py: singular value spectra of the quad79 complex Jacobian at saved solutions (re-solved from the saved data).
import sys, numpy as np
src = open('quad79.py').read()
seed = int(sys.argv[1])
# rebuild the solver objects for this seed by running the 'c' branch with 0 starts
sys.argv = ['quad79.py', 'c', str(seed), '0']
code = src.split("    sols = []")[0]
exec(code)
d = np.load(f'quad79_c_{seed}.npz')
for k in range(len(d['Z'])):
    Z = d['Z'][k]
    # recover N in the chart: Z = F [I|N]^T  -> coordinates C = F^+ Z (8 x 4) = [I; N^T]
    C = np.linalg.lstsq(F, Z, rcond=None)[0]
    N = C[4:].T
    v = np.concatenate([N.ravel(), d['s'][k], d['t'][k]])
    R, J = res_jac(v)
    sv = np.linalg.svd(J, compute_uv=False)
    print(k, f"|R| {np.linalg.norm(R):.1e}", ' '.join(f"{x:.1e}" for x in sv[24:]))
