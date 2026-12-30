# Session 99: put the 4 real covers into a real affine frame; totally real fibre; j-invariant (PARI ellfromeqn).
import numpy as np, pickle, itertools, cypari
import util99 as U
pari = cypari.pari
C = pickle.load(open('covers99.pkl','rb'))
def compose_aff(P, p0, u1, u2):  # P(x,w) with (x,w) = p0 + X u1 + W u2
    from fam99 import compose
    M = np.array([[u1[0], u2[0]], [u1[1], u2[1]]]); return compose(P, M, p0)
out = []
for inv, z, br in C['covers']:
    if abs(inv.imag) > 1e-9: continue
    e = U.mat(z[:10]); g = U.mat(z[10:20]); bs = np.sort(br.real)
    ts = [(bs[0]+bs[1])/2, (bs[1]+bs[2])/2]
    sig = U.find_sigma(U.fibre(e, g, ts[0]))
    Aff = sig[0][0]; M = Aff[:2,:].T; v = Aff[2,:]   # sigma(p) = M conj(p) + v
    # real-linear map u -> M conj(u) on C^2 = R^4
    R4 = np.zeros((4,4))
    for k in range(4):
        u = np.zeros(4); u[k] = 1; uc = u[:2] + 1j*u[2:]; im = M @ np.conj(uc); R4[:,k] = np.concatenate([im.real, im.imag])
    Uu, Ss, Vt = np.linalg.svd((np.eye(4)+R4)/2); B = Uu[:, :2]
    u1 = B[:2,0] + 1j*B[2:,0]; u2 = B[:2,1] + 1j*B[2:,1]
    # base point: a real fibre point
    F = U.fibre(e, g, ts[0]); img = np.array([np.array([c[0],c[1],1]) @ Aff for c in np.conj(F)])
    p0 = [F[k] for k in range(9) if np.linalg.norm(img[k]-F[k]) < 1e-6][0]
    import fam99
    Mx = np.array([[u1[0], u2[0]], [u1[1], u2[1]]])
    eR = fam99.compose(e, Mx, p0); gR = fam99.compose(g, Mx, p0)
    k = np.unravel_index(np.argmax(abs(eR)), eR.shape); eR = eR / eR[k]
    k2 = np.unravel_index(np.argmax(abs(eR.real)), eR.shape); mu_im = gR.imag[k2]/eR.real[k2]
    gR = gR - 1j*mu_im*eR
    print('max imag parts: e', np.max(abs(eR.imag)), ' g', np.max(abs(gR.imag)))
    eR = eR.real; gR = gR.real
    # j-invariant
    X, W = pari('x'), pari('y')
    Pe = sum(pari(repr(float(eR[i,j]))) * X**i * W**j for (i,j) in U.MON)
    try: j = pari(f'ellinit(ellfromeqn({Pe})).j')
    except Exception: j = float('nan')
    # totally real fibre: interval with 9 real points
    counts = U.realinfo(eR.astype(complex), gR.astype(complex), br)
    out.append(dict(inv=inv.real, br=bs, e=eR, g=gR, j=float(j), counts=counts))
    print('inv', inv.real, ' j =', float(j), ' real counts', counts)
pickle.dump(out, open('real99.pkl','wb'))
