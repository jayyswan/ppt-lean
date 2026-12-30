"""Two different S35 specializations at each smooth paired plane."""
from flint import fmpz_mat, nmod_poly
from shear_planes import examples, tangent, resultant, sp


def group(L,M,k):
    r = resultant(L,M,k)
    assert r.degree()==35
    mask = (1<<36)-1
    prime = odd = None
    patterns = {}
    for p in sp.primerange(1009,5000):
        if p%4!=1:
            continue
        g = nmod_poly([int(v)%p for v in r.coeffs()],p)
        if g.degree()!=35 or g.gcd(g.derivative()).degree():
            continue
        deg = sorted(f.degree() for f,e in g.factor()[1])
        patterns[p] = deg
        bits = 1
        for i in deg:
            bits |= bits<<i
            if 17<i<=32 and sp.isprime(i) and not prime:
                prime = (p,i)
        mask &= bits
        if len(deg)%2==0 and not odd:
            odd = p
        if len(patterns)>=3 and mask==1+(1<<35) and prime and odd:
            print(k,'last',p,'cycle',prime,'odd',odd)
            return patterns
    raise AssertionError((k,mask,prime,odd))


if __name__=='__main__':
    for L,M,k in examples():
        A = tangent(L,k)
        K,d = A.nullspace()
        assert d==5
        w = [1,-2,3,-4,5]
        B = K*fmpz_mat([[j] for j in w+[0]*13])
        N = [[int(B[3*i+j,0]) for j in range(3)] for i in range(6)]
        assert (A*B).entries().count(0)==13
        old = group(L,M,k)
        new = group(L,N,k)
        print('[exact mod p] distinct at',next(p for p in old if p in new and old[p]!=new[p]))
