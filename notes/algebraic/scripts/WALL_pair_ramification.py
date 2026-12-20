"""Exact checks for Wall-Pair-Ramification.md §§3, 6, 7. Python 3.12."""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb, factorial, prod
from sympy import primerange
if __package__:
    from .WALL_affine_readout import structures
else:
    from WALL_affine_readout import structures


def cycles(action, domain):
    rest=set(domain)
    lengths=[]
    while rest:
        x=next(iter(rest))
        length=0
        while x in rest:
            rest.remove(x)
            x=action(x)
            length+=1
        lengths.append(length)
    return sorted(lengths)


def act_on_structure(perm, S):
    return tuple(sorted(tuple(sorted(perm[i] for i in face)) for face in S))


def count(n, j, perm):
    def act(item):
        t,p=item
        return tuple(perm[x] for x in t),tuple(sorted(perm[x] for x in p))
    marks=list(permutations(range(n),j))
    marked_pairs=[(t,p) for t in marks for p in combinations(range(n),2) if not set(t)&set(p)]
    # Subtract the cycles lost on the marked base itself.
    return len(cycles(lambda t: tuple(perm[x] for x in t),marks))-F(len(cycles(act,marked_pairs)),comb(n-j,2))


def check():
    O=structures()
    for perm,expected in [([1,0,2,3,4,5,6,7],[2]*15),
                          ([1,2,3,4,5,6,0,7],[1,1]+[7]*4),
                          ([1,0,3,2,5,4,7,6],[1]*14+[2]*8)]:
        assert cycles(lambda S:act_on_structure(perm,S), O[0]+O[1])==expected
    print("30 structures: transposition, 7-cycle and conjugation cycles verified")
    expected={(9,0):F(25,9),(9,1):F(117,7),(10,0):F(8,3),(10,1):F(148,9),(10,2):F(120)}
    for (n,j),B in expected.items():
        b=1+n%2
        l,m=n-b,n-j
        L=(n+b-1)*prod(range(n-1-j,n-1))
        t=prod(range(b-j+1,b+1))
        finite=F(L*(m-2),comb(m,2))
        trans=[1,0]+list(range(2,n))
        long=list(range(1,l))+[0]+list(range(l,n))
        assert (n+b-1)*count(n,j,trans)==finite
        assert finite+count(n,j,long)==B
        assert min(F(L,4)+t*F(l-1,2*l),F(L*(m+2),4*m),F(L*m,4*(m-1)),
                   F(3*L*(m-3),m*(m-1))+F(t,2))>B
        if m==8:
            affine=F(L,2)+F(t*24,30)
            assert affine=={9:F(183,5),10:F(280)}[n]
        print(f"n={n} j={j}: B={B}, including {finite} over finite branches")
    for h,order in ((13,168),(27,20160)):
        orders=[]
        for p in primerange(2,h+1):
            a=1
            while p**a<=h:
                orders.append(prod(p**a-p**i for i in range(a)))
                a+=1
        assert max(orders)==order
    max_t=1
    for p in primerange(2,28):
        v,k=0,factorial(27)
        while k%p==0:
            v+=1
            k//=p
        max_t*=p**(v//8)
    assert max_t==12
    print("Linear group maxima and simple factor order bound verified")


if __name__=="__main__":
    check()
