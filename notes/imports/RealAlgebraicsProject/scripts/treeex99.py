# exact form of the dessin A^3 B - k x C^2 ... normalised a1 = 1, over Q(sqrt(-3)); exact PARI check
import numpy as np, mpmath as mp, cypari
pari = cypari.pari; mp.mp.dps = 60
S = np.load('tree99.npy')
def F(*v):
    a1,a0,b2,b1,b0,c3,c2,c1,c0 = v
    A=[1,a1,a0]; B=[1,b2,b1,b0]; C=[1,c3,c2,c1,c0]
    def mul(p,q):
        r=[0]*(len(p)+len(q)-1)
        for i,a in enumerate(p):
            for j,b in enumerate(q): r[i+j]+=a*b
        return r
    L=mul(mul(mul(A,A),A),B); R=mul([1,0],mul(C,C)); d=[L[i]-R[i] for i in range(10)]; return d[1:9]+[d[9]-1]
v = mp.findroot(F, [mp.mpc(complex(x)) for x in S[0]], tol=mp.mpf(10)**-55)
a1 = v[0]
vals = dict(a0=v[1]/a1**2, b2=v[2]/a1, b1=v[3]/a1**2, b0=v[4]/a1**3, c3=v[5]/a1, c2=v[6]/a1**2, c1=v[7]/a1**3, c0=v[8]/a1**4, k=1/a1**9)
s3 = mp.sqrt(3)
ex = {}
for n, z in vals.items():
    # z = p + q*sqrt(-3), p, q rational
    p = pari(f'bestappr({mp.nstr(z.real, 50)}, 10^20)'); q = pari(f'bestappr({mp.nstr(z.imag/s3, 50)}, 10^20)')
    ex[n] = f"(({p})+({q})*w)"
    print(n, '=', p, '+', q, '*sqrt(-3)')
# exact verification in Q(w), w^2 = -3
A = f"x^2+x+{ex['a0']}"; B = f"x^3+{ex['b2']}*x^2+{ex['b1']}*x+{ex['b0']}"; C = f"x^4+{ex['c3']}*x^3+{ex['c2']}*x^2+{ex['c1']}*x+{ex['c0']}"
chk = pari(f"lift(Mod(({A})^3*({B}) - x*({C})^2 - ({ex['k']}), w^2+3))")
print('exact identity A^3 B - x C^2 = k in Q(sqrt-3):', chk == 0)
open('tree99_exact.gp','w').write(f"\\\\ session 99: PGammaL(2,8) polynomial dessin over Q(w), w^2 = -3\nA = {A};\nB = {B};\nC = {C};\nk = {ex['k']};\n")
