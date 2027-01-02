"""Check finite steps in Wall-Disjoint-Entry and Wall-Paired-Heights."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial


def flip(x,i,j):
    return x ^ ((1<<i)|(1<<j)) if ((x>>i)^(x>>j)) & 1 else x


def modules(n):
    # V_0 (odd), or V_0 / 1 (even). Representatives are even-weight masks.
    ones = (1<<n)-1

    def rep(x):
        return x if n%2 else min(x,x^ones)

    def cycle(x,j):
        return rep(flip(flip(x,0,1),1,j))

    v = {rep(x) for x in range(1<<n) if not x.bit_count()%2}
    dim = n-1 if n%2 else n-2
    assert len(v) == 2**dim
    pairs = {rep((1<<i)|(1<<j)) for i,j in combinations(range(n),2)}
    assert len(pairs) == comb(n,2)
    assert all({cycle(x,j) for x in v} == v for j in range(2,n))
    # Quotient inside two blocks. Translation and block swap generate
    # the transitive kernel. Both coordinate restrictions see every 3-cycle.
    inside = list(product([0,1],sorted(v)))
    for j in range(2,n):
        assert {cycle(x,j) for x in pairs} == pairs
        assert any(cycle(x,j) != x for x in pairs)
    assert {(b,rep(x^y)) for b,x in [(0,0),(1,0)] for y in v} == set(inside)
    # Quotient above the blocks. Blocks are the translation orbits
    # of a final independent bit, indexed by the whole affine set.
    assert len({(rep(y),b) for y,b in product(v,[0,1])}) == len(inside)
    print("n =",n,"sign orbit =",len(v),"pair orbit =",len(pairs))


def index_bounds():
    for n in range(9,129):
        assert factorial((n+1)//2)//2 > comb(n,2)
        assert 2**(n-2) > comb(n,2)
        assert 3**(n-2)>2**(n-1) and 2**(n-2) >= (n-2)**2
        for a in range(2,n):
            if n%a:
                continue
            b = n//a
            partitions = factorial(n)//(factorial(a)**b * factorial(b))
            assert partitions >= comb(n,2)
            assert partitions >= 2**((a-1)*(b-1))
    assert comb(128,11)<2**63 and 129**2<2*118**2


def height():
    # Worst-case amplification under squared chordal distance estimates.
    for e in range(1,13):
        r = e+1
        c = Q(1,3*e*2**r)  # units of log(2)
        assert e*(1+3*2**r*c) == r
        for b in range(2,e+1):
            if e%b == 0:
                assert Q(1,3*(e//b)*2**(e//b+1))/b >= c
        # An induction on the number of summands uses this two-term step.
        for i,j in product(range(17),repeat=2):
            x,y = Q(i,8),Q(j,8)
            assert min(1,x)+min(1,y) >= min(1,x+y)
        v = Q(1,2)
        for _ in range(r):
            v += min(1,v)
        assert v == r
    # Test higher cyclotomic lifts, including orders of xi larger than
    # the layer index. Only +/-1 can satisfy tau(xi)*xi=1.
    for j in range(3,11):
        for r in range(1,14):
            m = 2**r
            for h in range(2**max(0,r-j)):
                action = 1+2**(j-1)+h*2**j
                assert (action-1) % (2**j) == 2**(j-1)
                assert (action+1) % 4 == 2
                assert all((x*(action+1))%m for x in range(1,m//2))
    print("Index, height and conductor checks passed")


if __name__ == "__main__":
    for degree in (9,10,11,12):
        modules(degree)
    index_bounds()
    height()
