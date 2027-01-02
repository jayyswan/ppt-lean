"""Exact check of Wall-Cosine-Offset-Composition §§3–4. Requires python-flint.

The inverse gets a dense integral polynomial, a fixed cosine rule and
the public chart at 230341. The output is checked coefficient by coefficient.
"""
from math import prod
from flint import (fmpz, fmpz_poly, fmpz_mod_poly_ctx, nmod_poly, nmod_mat,
                   ctx, arb)
from WALL_inertia_cycles import (fixed_shifts, residue_weights, norm_poly,
                                 check_face, prime)

H = [-5,-7,18,14,-12,-7,2,1]   # C_7 + 2 C_6 - 1
P5,P7,P0,P1 = 139967,218797,230341,303593
PRIMES = [P5,P7,P0,P1]
K = 7
N = K*2**(K-1)
B0 = fixed_shifts(K)
A0 = [6**i + i*i for i in range(K)]
ctx.prec = 512


def horner(coeffs,x):
    y = 0
    for a in reversed(coeffs):
        y = y*x+a
    return y


def interpolate(xs,ys,mod=None):
    # Lagrange interpolation, also over the reals for making the fixture.
    result = [0]*len(xs)
    for i,x in enumerate(xs):
        row = [1]
        den = 1
        for j,z in enumerate(xs):
            if i==j:
                continue
            den *= (x-z)
            row = [a-z*b for a,b in zip([0]+row,row+[0])]
        if mod is None:
            scale = ys[i]/den
        else:
            scale = int(ys[i])*pow(int(den),-1,mod) % mod
        result = [a+scale*b for a,b in zip(result,row)]
    return [int(a)%mod for a in result] if mod else result


def local_roots(p,e):
    xs = sorted(int(x) for x,m in nmod_poly(H,p).roots() if m==1)
    assert len(xs)==K
    deriv = [j*a for j,a in enumerate(H)][1:]
    d = 1
    while d<e:
        d = min(2*d,e)
        mod = p**d
        fm = fmpz(mod)
        xs = [int((x-horner(H,x)*pow(horner(deriv,x),-1,fm))%fm)
              for x in map(fmpz,xs)]
    assert all(horner(H,x)%p**e == 0 for x in xs)
    return xs


def real_roots():
    zs = fmpz_poly(H).complex_roots()
    assert len(zs)==K and all(z.imag==0 and e==1 for z,e in zs)
    xs = sorted(z.real for z,e in zs)
    assert xs[0] < -2 < xs[1] and xs[-1]<2
    return xs


def conjugates(P,Q):
    xs = real_roots()
    return [horner(P,x) for x in xs],[horner(Q,x) for x in xs]


def local_lists(p):
    if p in (P5,P7):
        return B0,residue_weights(5 if p==P5 else 7,p,B0)
    return B0,[6**i*(1 if p==P0 else 134) + i*i for i in range(K)]


def make_parameters():
    # Prescribe four reductions in the field, then approximate real
    # conjugates by rounding within the resulting congruence class.
    M = prod(PRIMES)
    D = 10**6*M
    xs = real_roots()
    result = []
    for j in (0,1):
        ideal = interpolate(xs,[D*(1296 if j==0 else 6)**i for i in range(K)])
        rows = [interpolate(local_roots(p,1),local_lists(p)[j],p) for p in PRIMES]
        values = []
        for t,col in zip(ideal,zip(*rows)):
            a = sum(c*(M//p)*pow(M//p,-1,p) for c,p in zip(col,PRIMES)) % M
            values.append(a+M*int(((t-a)/M+arb(0.5)).floor().unique_fmpz()))
        result.append(values)
    P,Q = result
    assert all(abs(x)*2 < P0**11 for x in P+Q)
    B,A = conjugates(P,Q)
    for i,(b,a) in enumerate(zip(B,A)):
        assert 99*D*1296**i < 100*b < 101*D*1296**i
        assert 99*D*6**i < 100*a < 101*D*6**i
    return P,Q


def reduce_at(g,p):
    return nmod_poly([int(c%p) for c in g.coeffs()],p)


def degrees(g,p):
    factors = reduce_at(g,p).factor()[1]
    assert all(e==1 for h,e in factors)
    return sorted(h.degree() for h,e in factors)


def cosine_check():
    x = fmpz_poly([0,1])
    h = fmpz_poly(H)
    a,b = 2,x
    for _ in range(6):
        a,b = b,x*b-a
    assert h==b+2*a-1
    assert h(-3)<0<h(-2)
    assert all((-1)**i*(4*(-1)**i-1)>2 for i in range(7))
    assert degrees(h,41)==[7] and degrees(h,3)==[2,5]
    for p in PRIMES:
        assert prime(p) and degrees(h,p)==[1]*7
    print("S_7 cosine field, six interior readings and trace recovery")


def verify(f):
    for r,p in [(5,P5),(7,P7)]:
        assert (p-1)%r and p>2*N
        assert check_face(reduce_at(f,p),p,r)
        assert f[0]%p==0 and f[0]%(p*p)
        print("Single cycle of length",r,"at",p,"constant/p mod p",f[0]//p%p)
    assert degrees(f,P0)==[1,447] and degrees(f,P1)==[2,9,9,61,367]
    print("S_448, disjoint from the degree-seven splitting field")
    assert f.degree()==N and f[N]==1 and all(f)
    P,Q = recover(f)
    print("Recovered b polynomial:",P)
    print("Recovered a polynomial:",Q)
    # The same rows match the perturbation but the full equality fails.
    g = f+fmpz_poly([0]*14+[1])
    assert proposal(g)==(P,Q) and f!=g
    print("Changed coefficient 14 preserves proposal and fails full equality")
    # Check the local hypothesis of Section 4 on the recovered data.
    p = 67
    assert fmpz_poly(H).discriminant()%p==0
    assert fmpz_poly(H).discriminant()%(p*p)!=0
    h,b,a = (nmod_poly(row,p) for row in (H,P,Q))
    assert h.gcd(h.derivative())==nmod_poly([-55,1],p)
    assert b.derivative()(55)==66 and a(55)==58
    assert (b-int(b(55))).gcd(h).degree()==1
    print("Quadratic collision at 67, nonzero common weight and unit shift derivative")
    B,A = conjugates(P,Q)
    assert all(x<y for x,y in zip(B,B[1:]))
    S = sum(A)
    h = B[-1]
    assert S*S>2*h
    L,U = S*S-2*h,S*S+2*h
    assert (4*L+U)/5<S*S-h and 9*S**6 > (S*S+h)**3
    for a,b in zip(A,B):
        q2 = (L+b)/(U+b)
        d2 = a*a*(U+b)/(L+b)**2
        assert 0<q2<1 and d2>0
    print("Largest root crop and positive squared offset settings checked")
    return P,Q


def replay():
    if not __debug__:
        raise RuntimeError("This replay needs Python assertions enabled")
    cosine_check()
    public_input = expanded(*make_parameters())
    print("Dense input ready, constant bit length",public_input[0].bit_length())
    # No parameter data flow to the inverse beyond the polynomial.
    assert verify(public_input)==tuple(make_parameters())


def expanded(P,Q):
    # Signed integer lift at one split prime. For |X|=1 use the
    # product bound on (1) and Cauchy's inequality on each coefficient.
    B,A = conjugates(P,Q)
    assert all(b>2 for b in B)
    bound = prod(int((b+1).upper().ceil().unique_fmpz())**64 for b in B)
    bound *= int((1+sum(abs(a) for a in A)).upper().ceil().unique_fmpz())**128
    e = (2*bound).bit_length()//(P0.bit_length()-1)+1
    mod = P0**e
    assert mod > 2*bound
    zs = local_roots(P0,e)
    b = [horner(P,fmpz(z))%mod for z in zs]
    a = [horner(Q,fmpz(z))%mod for z in zs]
    g = modular_norm(a,b,mod)
    cs = [int(c) for c in g.coeffs()]
    return fmpz_poly([c-mod if 2*c>mod else c for c in cs])


def modular_norm(weights,shifts,mod):
    # Same monomial multiplication as WALL_inertia_cycles.norm_poly.
    # Use an arbitrary-precision modulus for the integer lift.
    poly = fmpz_mod_poly_ctx(mod)
    terms = {127:poly([1])}
    for i,a in enumerate(weights):
        terms[127 ^ (1<<i)] = poly([a])
    squares = [poly([1])]
    for b in shifts:
        squares += [h*poly([b,1]) for h in squares]
    for j in range(K):
        out = {}
        for r,a in terms.items():
            for s,b in terms.items():
                if s>r or (r^s)&(1<<j):
                    continue
                c = a*b*squares[r&s]
                if s!=r:
                    c *= 2
                if r&(1<<j):
                    c = -c
                out[r^s] = out.get(r^s,poly([]))+c
        terms = out
    return terms[0]


def chart():
    p = P0
    v = B0+A0
    base = norm_poly(A0,B0,p*p)
    cols = []
    for j in range(2*K):
        u = v.copy()
        u[j]+=p
        diff = norm_poly(u[K:],u[:K],p*p)-base
        cols.append([int(diff[i])//p for i in range(N)])
    m = nmod_mat(cols,p)
    echelon,rank = m.rref()
    assert rank==2*K
    indices = [next(j for j in range(N) if echelon[i,j]) for i in range(rank)]
    J = nmod_mat([[col[i] for col in cols] for i in indices],p)
    return indices,J.inv()


def proposal(f):
    ids,inv = chart()
    print("Jacobian pivots",ids)
    p = P0
    v = [x%p for x in B0+A0]
    t = p
    for _ in range(10):
        g = modular_norm(v[K:],v[:K],t*p)
        rhs = []
        for i in ids:
            a = (int(f[i]%(t*p))-int(g[i]))%(t*p)
            if a%t:
                return None
            rhs.append([a//t])
        step = inv*nmod_mat(rhs,p)
        v = [a+t*int(step[j,0]) for j,a in enumerate(v)]
        t*=p
    zs = local_roots(p,11)
    P,Q = [[x-t if 2*x>t else x for x in interpolate(zs,y,t)]
           for y in (v[:K],v[K:])]
    return P,Q


def recover(f):
    result = proposal(f)
    if result is None:
        return None
    P,Q = result
    if any(a<=0 for row in conjugates(P,Q) for a in row) or expanded(P,Q)!=f:
        return None
    return P,Q


if __name__ == "__main__":
    replay()
