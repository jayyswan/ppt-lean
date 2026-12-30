# tors86.py: real roots of division polynomials and of the l-isogeny polynomial Phi_l(X, j(E)) for a non-CM
# curve over Q, and Frobenius cycle types of the isogeny polynomial (big image check).
# Usage: python3 tors86.py a b l1,l2,...   (curve y^2 = x^3 + a x + b)
import sys, cypari
pari = cypari.pari
pari.allocatemem(2 * 10**9)
a, b = int(sys.argv[1]), int(sys.argv[2])
ells = [int(t) for t in sys.argv[3].split(',')]
E = pari('ellinit([0,0,0,%d,%d])' % (a, b))
j = pari('(%s).j' % E)
print('curve y^2 = x^3 + %d x + %d, j =' % (a, b), j, ' disc sign:', pari('sign((%s).disc)' % E),
      ' CM:', pari('ellisotree') is not None and pari('elliscm(%s)' % E) if False else pari('ellj(%s)' % 'quadgen(-4)') if False else '')
for l in ells:
    psi = pari('elldivpol(%s, %d)' % (E, l))
    deg = pari('poldegree')(psi)
    rr = pari('polsturm')(psi)
    fac = pari('factor')(psi)
    fdeg = [int(pari('poldegree')(fac[0][i])) for i in range(len(fac[0]))]
    Phi = pari('subst(polmodular(%d), y, %s)' % (l, j))  # polmodular(l) in x, y; specialise y = j(E)
    dPhi = pari('poldegree')(Phi)
    rPhi = pari('polsturm')(Phi)
    fPhi = pari('factor')(Phi)
    fPdeg = [int(pari('poldegree')(fPhi[0][i])) for i in range(len(fPhi[0]))]
    # Frobenius cycle types of Phi mod p (degrees of irreducible factors) for small good primes
    types = {}
    p = 3; cnt = 0
    while cnt < 60:
        p = int(pari('nextprime')(p + 1))
        try:
            if int(pari('polisirreducible')(Phi)) == 0: break
            if pari('Mod(%s, %d)' % (pari('poldisc')(Phi), p)) == 0: continue
            if int(pari('denominator(content(%s))' % Phi)) % p == 0: continue
            ff = pari('factormod')(Phi, p)
            t = tuple(sorted([int(pari('poldegree')(ff[0][i])) for i in range(len(ff[0]))], reverse=True))
            types[t] = types.get(t, 0) + 1; cnt += 1
        except Exception as e:
            print('  p', p, 'skipped:', e); cnt += 1
    print('l = %d: psi_l degree %d, real roots %d (expected l - 1 = %d), factor degrees %s' % (l, deg, rr, l - 1, fdeg))
    print('       Phi_l(X, j) degree %d, real roots %d (expected 2), factor degrees %s' % (dPhi, rPhi, fPdeg))
    print('       Frobenius factor-degree types of Phi_l mod p (60 primes):', dict(sorted(types.items(), key=lambda kv: -kv[1])))
