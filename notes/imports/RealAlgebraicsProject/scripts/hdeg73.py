# Session 73: degree and factorisation of the egg-row condition on lines, exact mod p (split model).
# Condition H: q4 = chi_u - T_u^2 has a double root (T_u = polynomial square root of chi_u to degree 5).
# Usage: python3 hdeg73.py <XA|gen|V3x> <p> <nlines> <seed>
#   XA  : random F_p-lines in X_A = {sum x = sum x^3 = 0} (the egg x (x^5 +- x^3) sub-row)
#   gen : random F_p-lines in the trace-zero hyperplane (general shape, before the rationality condition)
# Prints deg_t disc_x(q4) and its factor degrees over F_p (squarefree part and multiplicities).
import sys, random
import cypari
pari = cypari.pari
pari.allocatemem(2*10**9)

def line_XA(p, rng):
    # A in X_A(F_p): random point on the cubic via random line through 0? search A with sum A = 0, sum A^3 = 0
    while True:
        A = [rng.randrange(p) for _ in range(9)]; A.append((-sum(A)) % p)
        if sum(a**3 for a in A) % p == 0 and any(A): break
    # B: sum B = 0, sum A^2 B = 0 (linear), then sum A B^2 = 0, sum B^3 = 0 by search
    tries = 0
    while True:
        tries += 1
        B = [rng.randrange(p) for _ in range(8)]
        # solve for B8, B9 from the two linear conditions
        s1 = sum(B) % p; s2 = sum(A[i]**2*B[i] for i in range(8)) % p
        a8, a9 = A[8]**2 % p, A[9]**2 % p
        det = (a9 - a8) % p
        if det == 0: continue
        # B8 + B9 = -s1, a8 B8 + a9 B9 = -s2
        B9 = ((-s2 + a8*s1) * pow(det, -1, p)) % p
        B8 = (-s1 - B9) % p
        B = B + [B8, B9]
        if sum(A[i]*B[i]**2 for i in range(10)) % p == 0 and sum(b**3 for b in B) % p == 0:
            if len(set((A[i]*7 + B[i]) % p for i in range(10))) > 1:
                return A, B, tries

def line_gen(p, rng):
    A = [rng.randrange(p) for _ in range(9)]; A.append((-sum(A)) % p)
    B = [rng.randrange(p) for _ in range(9)]; B.append((-sum(B)) % p)
    return A, B, 1

def q4disc(A, B, p):
    x, t = pari('x'), pari('t')
    chi = pari(1)
    for a, b in zip(A, B):
        chi = chi * (x - (a + b*t))
    chi = pari('Mod(1,%d)' % p) * chi
    # polynomial square root T = x^5 + tau1 x^4 + ... + tau5
    c = [pari.polcoef(chi, 10 - k, 'x') for k in range(11)]  # c[k] = coeff of x^(10-k)
    tau = [pari(1)]
    inv2 = pari('Mod(%d,%d)' % ((p + 1)//2, p))
    for k in range(1, 6):
        s = c[k] - sum(tau[i]*tau[k - i] for i in range(1, k))
        tau.append(s*inv2)
    T = sum(tau[k]*x**(5 - k) for k in range(6))
    q4 = chi - T*T
    q4 = pari.lift(q4)
    q4 = pari('Mod(1,%d)' % p) * q4
    d = pari.poldisc(q4, 'x')
    return pari.lift(d), q4

def main():
    kind, p, n, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    rng = random.Random(seed)
    for i in range(n):
        A, B, tries = (line_XA if kind == 'XA' else line_gen)(p, rng)
        d, q4 = q4disc(A, B, p)
        dd = pari('Mod(1,%d)' % p) * d
        deg = pari.poldegree(dd, 't')
        f = pari.factor(dd)
        degs = sorted([(int(pari.poldegree(f[0][j], 't')), int(f[1][j])) for j in range(len(f[0]))], reverse=True)
        print('line', i, 'tries', tries, 'deg_t disc =', deg, ' factors (deg, mult):', degs, flush=True)

if __name__ == '__main__':
    main()
