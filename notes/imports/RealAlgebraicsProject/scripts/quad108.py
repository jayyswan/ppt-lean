# quad108.py (session 108): which quadric reaches order 4 = 2n at the node N = (1^5,(-1)^5) of Vbar?
# Tests candidate forms with the machinery of ord108.py (run() and monos() are exec'd from it).
import sys
src = open('ord108.py').read()
head = src.split("print('mode', mode")[0]
sys.argv = ['ord108.py', 'node', '2']
exec(head)
import sympy as sp
N = [1]*5 + [-1]*5
cands = {
 'sum N_i y_i^2': sum(N[i]*y[i]**2 for i in range(10)),
 'sum y_i^2 - 10 y0^2': sum(e**2 for e in y) - 10*y[0]**2,
 'sum N_i y_i^4 (quartic)': sum(N[i]*y[i]**4 for i in range(10)),
 'sum y_i^4 - 10 y0^4 (quartic)': sum(e**4 for e in y) - 10*y[0]**4,
}
def order(f, Kmax=7):
    fp = sp.Poly(sp.expand(f), *loc)
    best = 0
    for K in range(1, Kmax + 1):
        cols, idx, R, rank = run(K, 0)
        # reduce truncation of f modulo row space: append as a row and compare ranks
        from flint import nmod_mat
        M = nmod_mat(rank + 1, len(cols), P)
        for i in range(rank):
            for j in range(len(cols)):
                c = int(R[i, j])
                if c: M[i, j] = c
        for m, c in zip(fp.monoms(), fp.coeffs()):
            if sum(m) < K: M[rank, idx[m]] = int(c) % P
        if M.rank() == rank: best = K
        else: break
    return best
for name, f in cands.items():
    print(name, ': ord_N =', order(f))
