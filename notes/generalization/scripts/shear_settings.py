"""Certify the 18 rational settings of SHEAR-OFFSETS, without root data."""
from flint import fmpq as Q, fmpq_mat
from legendre_shears import critical


def check(n,poles=None):
    f = critical(n)
    d = f.degree()
    assert d==11 and f.count_roots(0,1)==11
    X = fmpq_mat(d,d)
    I = fmpq_mat(d,d)
    for j in range(d):
        I[j,j]=1
        if j:
            X[j,j-1]=1
        X[j,d-1]=-Q(int(f.nth(j).p),int(f.nth(j).q))
    def T(A):
        return sum(A[i,i] for i in range(d))
    def variations(f):
        seq = [x>0 for x in f.coeffs() if x]
        return sum(x!=y for x,y in zip(seq,seq[1:]))
    delta = Q(1,10**6)
    picks = []
    for k in range(1,10):
        H = (X+I*k).inv()
        p = H*H
        U = p-I*(T(p)/d)
        V = T(U*p)
        assert V>0
        for j in ([poles[k-1]] if poles else range(1,100)):
            Y = (X-I*Q(j,100)).inv()
            A = Y*Y
            D = I-A*(d/T(A))
            C = D+U*((delta-T(D*p))/V)
            if T(C*H)>=0:
                continue
            R = (I*Q(1,8)-C).charpoly()
            if R[0] and variations(R)==1:
                assert T(C)==0 and T(C*p)==delta
                picks.append(j)
                break
        else:
            raise ArithmeticError((n,k))
    print('[exact] n',n,'poles / 100',picks)


if __name__=='__main__':
    check(23)
    check(24)
