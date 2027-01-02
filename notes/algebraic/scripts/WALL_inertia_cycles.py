"""Check Wall-Inertia-Cycles.md with python-flint and assertions enabled.

Polynomial coefficients use increasing degree. All arithmetic is exact.
Without arguments replay the proof. Pass --input FILE to test an integral
multiple of a polynomial with the same fixed shift rule. Use whitespace
between coefficients. Output settings specify the largest root.
"""
import argparse
from math import isqrt, lcm, prod
from pathlib import Path
from flint import fmpq, fmpz, fmpz_poly, nmod_poly


def norm_poly(weights, shifts, p=None, c=1):
    """Norm of c prod w_i + sum a_i prod_{j != i} w_j, w_i^2 = X+b_i."""
    def poly(coeffs):
        return fmpz_poly(coeffs) if p is None else nmod_poly(coeffs, p)

    k = len(shifts)
    assert len(weights) == k
    top = (1 << k)-1
    terms = {top: poly([c])}
    for i,a in enumerate(weights):
        terms[top ^ (1 << i)] = poly([a])
    zero = poly([])
    squares = [poly([1])]
    for b in shifts:
        squares += [q*poly([b,1]) for q in squares]

    for j in range(k):
        # Multiply by the conjugate in w_j via A^2 - w_j^2 B^2.
        # The common bits of two monomials give factors of X+b_i.
        next_terms = {}
        for mask,a in terms.items():
            for other,b in terms.items():
                target = mask ^ other
                if other > mask or target & (1 << j):
                    continue
                coeff = a*b*squares[mask & other]
                if mask != other:
                    coeff *= 2
                if mask & (1 << j):
                    coeff = -coeff
                next_terms[target] = next_terms.get(target,zero)+coeff
        terms = next_terms
    return terms[0]


def residue_weights(r,p,shifts,extra=0):
    # Nodes 0,1/b_1,...,1/b_r. Choose barycentric weights
    # to annihilate polynomials of degree < r, normalizing at 0.
    # Additional nodes can be included by taking a linear combination.
    k = len(shifts)
    nodes = [0] + [pow(b,-1,p) for b in shifts]
    assert len(set(nodes)) == k+1
    def contribution(last):
        indices = [*range(r),last]
        return {j: pow(prod(nodes[j]-nodes[t] for t in indices if j!=t),-1,p)
                for j in indices}
    u = contribution(r)
    for last in range(r+1,k+1):
        for j,v in contribution(last).items():
            u[j] = (u.get(j,0)+(extra+last)*v) % p
    scale = pow(u[0],-1,p)
    u = [u[j]*scale % p for j in range(k+1)]
    assert all(sum(v*pow(x,h,p) for v,x in zip(u,nodes)) % p == 0
               for h in range(r))
    return [v*36**i % p for i,v in enumerate(u[1:])]


def check_face(f,p,r):
    x = nmod_poly([0,1],p)
    h,rem = divmod(f,x**r)
    return (not rem and h[0] != 0 and h.gcd(h.derivative()).degree()==0)


def prime(n):
    return n>1 and all(n%i for i in range(2,isqrt(n)+1))


def initial(g,p,e,s):
    """Substitute X=pi^(-s)*Y where pi^e=p, then remove common pi powers."""
    terms = {}
    for j,a in enumerate(g.coeffs()):
        if not a:
            continue
        order = -s*j
        while a%p == 0:
            order += e
            a //= p
        terms[j] = order,int(a%p)
    least = min(v for v,_ in terms.values())
    indices = [j for j,(v,_) in terms.items() if v==least]
    # With s=0 also count integral roots that reduce to zero.
    lo = min(indices) if s else 0
    h = nmod_poly([terms[j][1] if j in indices else 0
                   for j in range(lo,max(indices)+1)],p)
    assert (not s or h[0]) and h.gcd(h.derivative()).degree()==0
    return h


def boundary():
    x = fmpz_poly([0,1])
    c = [2,x]
    for _ in range(2,13):
        c.append(x*c[-1]-c[-2])
    g = 29**8*31*c[12]-29*c[5]+31
    assert 2*29+31 < 2*g[12]  # endpoint signs on twelve cosine crops
    for p,e,s,w in [(29,5,1,5),(29,1,1,7),(31,7,1,7),(31,1,0,5)]:
        h = initial(g,p,e,s)
        assert h.degree()==w
        print("Boundary prime",p,"value",-s,"/",e,"reduction",h)
    for p,ds in [(5,[1,2,9]),(13,[1,11]),(23,[12])]:
        h = nmod_poly([int(a%p) for a in g.coeffs()],p)
        factors = h.factor()[1]
        assert sorted(q.degree() for q,_ in factors)==ds
        assert all(e==1 for _,e in factors)
    assert [i for i,x in enumerate(g.coeffs()) if x]==[0,1,2,3,4,5,6,8,10,12]
    print("Boundary group S_12 and twelve cosine crossings certified")


def fixed_shifts(k):
    return [1296**i for i in range(k)]


def fixture():
    shifts = fixed_shifts(7)
    p,q = 1009,1013
    u,v = residue_weights(5,p,shifts),residue_weights(7,q,shifts)
    # CRT for the two contact conditions, then a multiple of pq
    # making each weight close to 6^i times the same large constant.
    weights = [100*p*q*6**i + x + p*((y-x)*pow(p,-1,q)%q)
               for i,(x,y) in enumerate(zip(u,v))]
    M = 100*p*q
    assert all(M*6**i <= a < M*6**i*101//100 for i,a in enumerate(weights))
    assert 6**6 * 100 < M
    # At X=b_i, normalized main term >= 1/sqrt(2).
    # Other terms and constant sum to < 2*1.01/5 + 0.01.
    assert 2*(2*101+5)**2 < 500**2
    return norm_poly(weights,shifts)


def check_cycles(f):
    n = f.degree()
    assert n==448 and f[n]==1
    for p,r in [(1009,5),(1013,7)]:
        assert prime(p) and p>2*n and (p-1)%r
        reduced = nmod_poly([int(x%p) for x in f.coeffs()],p)
        assert check_face(reduced,p,r)
        assert f[0]%p == 0 and f[0]%(p*p) != 0
        print("p =",p,"isolated cycle",r,"first unit",reduced[r],
              "constant/p mod p",f[0]//p%p)
    expected = {1021:[1,3,3,4,7,430],1033:[4,6,9,13,28,41,64,84,199],
                1217:[1,2,67,153,225],1277:[2,2,25,40,379]}
    possible = set(range(1,n))
    for p,degs in expected.items():
        assert prime(p)
        reduced = nmod_poly([int(x%p) for x in f.coeffs()],p)
        factors = reduced.factor()[1]
        assert all(e==1 for _,e in factors)
        assert degs == sorted(h.degree() for h,e in factors)
        totals = {0}
        for d in degs:
            totals |= {s+d for s in totals}
        possible &= totals
    assert not possible  # transitive
    assert prime(379) and 379 > n//2  # primitive
    assert [d for d in expected[1217] if d%2==0] == [2]
    print("Group certificate passed, S_448")


def recover(f):
    """Only the input polynomial is passed in. The shift rule is public."""
    n = f.degree()
    k = 2
    while k*(1<<(k-1)) < n:
        k += 1
    if n != k*(1<<(k-1)):
        return None
    B = fixed_shifts(k)
    m = 1<<k
    weights = []
    for b in B:
        ratio = fmpq(f(-b),f[n]*prod((t-b)**(m//2) for t in B if t!=b))
        if ratio<=0:
            return None
        a = fmpq(ratio.p.root(m),ratio.q.root(m))
        if a**m != ratio:
            return None
        weights.append(a)
    denom = lcm(*(int(a.q) for a in weights))
    nums = [int(a*denom) for a in weights]
    if norm_poly(nums,B,c=denom)*f[n] != f*denom**m:
        return None
    return weights,B


def settings(data):
    weights,B = data
    s = sum(weights)
    b = B[-1]
    if s*s <= 2*b:
        raise ValueError("Outside the sufficient range for the fixed crop.")
    L,U = s*s-2*b,s*s+2*b
    # F increasing, x(1/2) < S^2-b and x(1) = S^2.
    assert (4*L+U)/5 < s*s-b < (L+U)/2 == s*s
    # F'(x) > 1/(6 S^2) follows by clearing positive denominators.
    assert 9*s**6 > (s*s+b)**3
    print("Recovered weights:",weights)
    print("Largest root in",s*s-b,s*s)
    print("Use the interval [1/2,1], L =",L,"U =",U)
    for a,shift in zip(weights,B):
        q2 = (L+shift)/(U+shift)
        d2 = a*a*(U+shift)/(L+shift)**2
        assert 0 < q2 < 1 and d2>0
        assert d2*q2**2 == a*a/(U+shift)
        print("q^2 =",q2,"d^2 =",d2)
    print("Offset the sum by +1. See Section 6 for the two intersections.")


def replay():
    boundary()
    f = fixture()
    check_cycles(f)
    assert sum(c!=0 for c in f.coeffs())==449
    print("Endpoint degree",f.degree(),"all 449 coefficients nonzero")
    data = recover(f)
    assert data is not None
    # Perturb away from every sample. The extracted weights agree
    # but the full product identity must fail.
    test = prod(fmpz_poly([b,1]) for b in data[1])
    assert all(test(-b)==0 for b in data[1])
    assert recover(f+test) is None
    print("Perturbation preserving all seven evaluations rejected")
    settings(data)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input",type=Path)
    args = parser.parse_args()
    if args.input is None:
        replay()
    else:
        f = fmpz_poly([fmpz(s) for s in args.input.read_text().split()])
        result = recover(f)
        if result is None:
            raise SystemExit("No exact match for the fixed shifts and rational weights.")
        settings(result)
