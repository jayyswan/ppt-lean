"""Certified affine-label resolvents for rational input. Wall-Affine-Readout.md §4.

Python 3.12, SymPy 1.12. Example:
    data = prepare(X**8 + X + 1)
    print(data.polynomials())       # no marks
For degrees 9 and 10 pass the known real roots in the original coordinates
as arguments to data.polynomials(...). Use SymPy symbols for a formal result.
The output variable T is the integral label 5h on the scaled roots.
"""
from dataclasses import dataclass
from itertools import combinations
from math import comb, lcm, prod

import sympy as sp
if __package__:
    from .WALL_affine_readout import structures, trinomial
else:
    from WALL_affine_readout import structures, trinomial

X, T, Z = sp.symbols("X T Z")
ORBITS = structures()
FACES = tuple(combinations(range(8), 4))


@dataclass(frozen=True)
class Ball:
    """Complex l1 ball centered at (x+iy)/K, radius e/K. K is a power of two."""
    x: int
    y: int
    e: int
    K: int

    def __neg__(self):
        return Ball(-self.x, -self.y, self.e, self.K)

    def __add__(self, other):
        if isinstance(other, int):
            return Ball(self.x + other*self.K, self.y, self.e, self.K)
        assert self.K == other.K
        return Ball(self.x + other.x, self.y + other.y, self.e + other.e, self.K)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if isinstance(other, int):
            return Ball(self.x*other, self.y*other, self.e*abs(other), self.K)
        assert self.K == other.K
        a, b, c, d = self.x, self.y, other.x, other.y
        err = ((abs(a)+abs(b))*other.e + (abs(c)+abs(d)+other.e)*self.e)
        shift = self.K.bit_length()-1
        return Ball((a*c-b*d) >> shift, (a*d+b*c) >> shift, (err >> shift)+3, self.K)

    __rmul__ = __mul__

    def integer(self):
        z = (self.x+self.K//2)//self.K
        if self.e*2 >= self.K:
            raise ArithmeticError("Need more bits for an integer trace")
        if abs(self.x-z*self.K)+abs(self.y) > self.e:
            raise ValueError("Trace enclosure contains no integer")
        return z


def root_balls(coeffs, bits):
    """Only the proposed centers use floating point. Certify by |f/f'|."""
    K = 1 << bits
    n = len(coeffs)-1
    assert coeffs[0] == 1
    guesses = sp.Poly.from_list(coeffs, X).nroots(n=bits//3+24, maxsteps=500)
    roots = []
    for z in guesses:
        a, b = [int(round(sp.Rational(t)*K)) for t in z.as_real_imag()]
        # Homogeneous Horner evaluation of K^n f(z) and K^(n-1) f'(z)
        x, y, u, v = 1, 0, 0, 0
        for i, c in enumerate(coeffs[1:], 1):
            u, v = a*u-b*v+x, a*v+b*u+y
            x, y = a*x-b*y+(c << (bits*i)), a*y+b*x
        # There is a root within 32/K in the Euclidean norm.
        if not u*u+v*v or n*n*(x*x+y*y) > 32**2*(u*u+v*v):
            raise ArithmeticError("Uncertified root center")
        if any((r.x-a)**2+(r.y-b)**2 <= 128**2 for r in roots):
            raise ArithmeticError("Root balls overlap")
        roots.append(Ball(a,b,64,K))
    assert len(roots) == n
    return roots


def monic(values):
    out = [1]
    for z in values:
        out = [1]+[a-b*z for a,b in zip(out[1:]+[0],out)]
    return out


def rows(x):
    face = {f:prod(x[i] for i in f) for f in FACES}
    e4 = sum(face.values())
    delta = prod(a-b for a,b in combinations(x,2))
    P, R = [monic(5*sum(face[c] for c in S)-e4 for S in orbit) for orbit in ORBITS]
    return [delta*delta]+[a+b for a,b in zip(P,R)]+[(a-b)*delta for a,b in zip(P,R)]


def evaluate(coeffs, z):
    v = 0
    for a in coeffs:
        v = v*z+a
    return v


@dataclass(frozen=True)
class Resolvent:
    scale: int
    marks: int
    Q: tuple
    numerators: tuple

    def polynomials(self, *marked):
        if len(marked) != self.marks:
            raise ValueError(f"Expected {self.marks} drawn real roots")
        marks = tuple(map(sp.sympify, marked))
        if any(a.has(sp.Float) for a in marks):
            raise ValueError("Use exact marked roots or symbolic placeholders")
        z = self.scale*sum(marks, sp.S.Zero)
        derivative = evaluate([c*(len(self.Q)-1-j) for j,c in enumerate(self.Q[:-1])], z)
        if derivative == 0:
            raise ValueError("Marking derivative vanishes")
        A = [evaluate(h,z)/derivative for h in self.numerators]
        w = sp.sqrt(A[0])
        return tuple(sp.Poly.from_list([(u+sign*v/w)/2 for u,v in zip(A[1:17],A[17:])],T)
                     for sign in (1,-1))


def recover(x, scale):
    n = len(x)
    N = comb(n,8)
    moments = [0]*(N+1)
    sums = [[0]*N for _ in range(33)]
    for marked in combinations(range(n), n-8):
        z = sum((x[i] for i in marked),Ball(0,0,0,x[0].K))
        powers = [Ball(x[0].K,0,0,x[0].K)]
        for k in range(N):
            powers.append(powers[-1]*z)
        moments = [a+b for a,b in zip(moments,powers)]
        data = rows([r for i,r in enumerate(x) if i not in marked])
        for col,d in zip(sums,data):
            for k in range(N):
                col[k] += powers[k]*d
    p = [v.integer() for v in moments]
    assert p[0] == N
    q = [1]
    for k in range(1,N+1):
        a = -sum(q[k-i]*p[i] for i in range(1,k+1))
        assert not a%k
        q.append(a//k)
    if not sp.Poly.from_list(q,Z).is_sqf:
        raise ValueError("Marking sums collide")
    def numerator(col):
        u = [v.integer() for v in col]
        return tuple(sum(q[i]*u[k-i] for i in range(k+1)) for k in range(N))
    return Resolvent(scale,n-8,tuple(q),tuple(map(numerator,sums)))


def prepare(f, bits=1024, attempts=4):
    f = sp.Poly(f,X)
    if f.domain not in (sp.ZZ,sp.QQ) or f.degree() not in (8,9,10) or not f.is_sqf:
        raise ValueError("Need a separable rational polynomial in X of degree 8 to 10")
    coeff = f.monic().all_coeffs()
    scale = lcm(*(int(c.q) for c in coeff))
    g = [int(c*scale**i) for i,c in enumerate(coeff)]
    for _ in range(attempts):
        try:
            return recover(root_balls(g,bits),scale)
        except ArithmeticError:
            bits *= 2
    raise ArithmeticError("Increase bits for this input")

def checks():
    # Independent comparison with integer Gaussian rows at each marking size.
    base = [(3**j,2**j) for j in range(4)]
    rows8 = [u+sign*v*sp.I for u,v in base for sign in (1,-1)]
    f = prod((X-u)**2+v*v for u,v in base)
    face = {c:sp.expand(prod(rows8[i] for i in c)) for c in FACES}
    exact = []
    for orbit in ORBITS:
        poly = sp.Poly(1,T,domain=sp.ZZ_I)
        for S in orbit:
            h = sp.expand(5*sum(face[c] for c in S)-sum(face.values()))
            poly *= sp.Poly(T-h,T,domain=sp.ZZ_I)
        exact.append(poly)
    for n in range(8,11):
        marked = [-17,-32][:n-8]
        data = prepare(f*prod(X-r for r in marked),bits=768)
        got = data.polynomials(*marked)
        assert {tuple(p.all_coeffs()) for p in got} == {tuple(p.all_coeffs()) for p in exact}
        print(f"n={n}, all {comb(n,8)} marks traced, Gaussian check passed",flush=True)
    # The independent formula in §3 uses h/2; the builder returns 5h.
    a = sp.Rational(1,16)
    w = sp.sqrt(1-7**7*256*a**8)
    f = X**8+X+1
    P, R = trinomial(ORBITS)
    got = prepare(f).polynomials()
    predicted = []
    for s in (1,-1):
        def coeff(j):
            u,v = P[j],R[j]
            sym = sum((u[k]+v[k])*a**(4*k)/2 for k in range(3))
            alt = sum((u[k]-v[k])*a**(4*k)/2 for k in range(2))
            return sp.expand(5**j*(sym+s*w*alt))
        predicted.append(tuple(coeff(j) for j in range(16)))
    assert {tuple(sp.expand(c) for c in p.all_coeffs()) for p in got} == set(predicted)
    print("Both trinomial orientations verified independently", flush=True)
    for n in (9,10):
        c = sp.chebyshevt(n,sp.I*X)
        f = sp.expand(c/sp.I-32*(1+2*X**2) if n==9 else c-32*X)
        data = prepare(f,bits=2048)
        assert sp.Poly(f,X).count_roots(-sp.oo,sp.oo)==n-8
        # Trace and coefficient identities independent of evaluating unknown roots.
        Q = sp.Poly.from_list(data.Q,Z)
        assert Q.diff()*2 == sp.Poly.from_list(data.numerators[1],Z)
        for i in (2,17,18):
            assert not any(data.numerators[i])
        # Nonzero resultants modulo a prime certify nonvanishing at every mark.
        def mod(c):
            return sp.Poly.from_list(c,Z,modulus=1000003)
        q = mod(data.Q)
        A = [mod(c) for c in data.numerators]
        deriv = q.diff()
        assert q.gcd(A[0]*deriv).degree()==0
        support = []
        for j in range(16):
            if j==1: continue
            v = A[0]*A[j+1]**2 - deriv*A[j+17]**2
            assert q.gcd(v).degree()==0
            support.append(15-j)
        print(f"Both orbit polynomials at all marks have support {support}",flush=True)
        print(f"n={n}, Chebyshev input, {33*comb(n,8)} integer traces certified, scale {data.scale}",flush=True)


if __name__=="__main__":
    checks()
