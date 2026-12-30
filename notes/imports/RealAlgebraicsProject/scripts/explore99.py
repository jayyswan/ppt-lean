# Session 99: walk over the 18 covers above the real configuration t^3 - 3t + 1 by half-twists of adjacent branch points;
# for each cover: affine invariant, reality (antiholomorphic affine sigma), real points per real interval.
import numpy as np, sys, pickle, itertools
exec(open('fam99.py').read().split("\nif __name__ == '__main__'")[0])
import util99 as U
D = pickle.load(open(sys.argv[1], 'rb'))
L, rhs, grp = D['L'], D['rhs'], D['grp']
def track_b(z, bpath, br, steps=120):
    for s in range(1, steps+1):
        nb = bpath(s/steps)
        z2, ok = newton(z, nb)
        if not ok: raise RuntimeError('newton failed %d' % s)
        z, br = z2, nb
    return z, br
def halftwist(br, i, j, sgn):
    m = (br[i]+br[j])/2
    def bp(tau):
        b = br.copy(); ph = np.exp(1j*np.pi*tau*sgn)
        b[i] = m + (br[i]-m)*ph; b[j] = m + (br[j]-m)*ph; return b
    return bp
def invariant(z, t=0.0):
    return U.invariant(mat(z[:10]), mat(z[10:20]), t), None
def realinfo(z, br): return U.realinfo(mat(z[:10]), mat(z[10:20]), br)
covers = []  # (inv, z, br)
z, br = D['z'], D['br'].copy()
queue = [(z, br)]
while queue and len(covers) < 18:
    z, br = queue.pop(0)
    # canonical label order: sort branch points by real part, permute grp-free since equations use br[grp[k]]
    inv, _ = invariant(z)
    if any(abs(inv - c[0]) < 1e-7*abs(inv) for c in covers): continue
    ri = realinfo(z, br)
    covers.append((inv, z, br)); print(len(covers), 'inv', np.round(inv, 10), 'real:', ri, flush=True)
    order = np.argsort(br.real)
    for (a, b) in [(order[0], order[1]), (order[1], order[2])]:
        for sgn in (1, -1):
            try:
                z2, br2 = track_b(z, halftwist(br, a, b, sgn), br)
                # snap branch points back exactly (they end at swapped positions)
                queue.append((z2, br2))
            except Exception as ex:
                print('track failed', ex, flush=True)
pickle.dump(dict(covers=[(c[0], c[1], c[2]) for c in covers], L=L, rhs=rhs, grp=grp), open('covers99.pkl', 'wb'))
print('done', len(covers))
