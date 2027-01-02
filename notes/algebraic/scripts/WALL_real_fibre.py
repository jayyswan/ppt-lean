"""Exact checks of Wall-Real-Fibre.md. Requires python-flint.

The degree-11 example is a test of the recognition and exterior-root
readout, not evidence that arbitrary fields have a slice generator.
"""
from fractions import Fraction
from math import isqrt
from flint import fmpz_poly, fmpz_mat, nmod_poly, fmpq_poly, fmpq_mat, fmpq
from RECOGNIZE_real_fibre import recognize

X = fmpz_poly([0, 1])
C = [fmpz_poly([2]), X]
for _ in range(1, 38):
    C.append(X*C[-1] - C[-2])


def check_fibres():
    # At any zero of C_m all identities hold in the quotient ring,
    # so these checks include the largest zero q and its negative.
    for l in range(4, 36):
        m = l if l % 2 else l-1
        other = 2*l-1-m
        assert not (C[m-1]+C[m+1]) % C[m]
        assert not (2*m*C[other].derivative() -
                    other*X*C[m].derivative()) % C[m]
        nonzero = C[m] // X
        A, B = C[l].derivative(), C[l-1].derivative()
        assert (A*B).gcd(nonzero).degree() == 0
        # Exceptional setting -A(q)/B(q). Second derivative cannot vanish.
        W = A.derivative()*B - A*B.derivative()
        assert W.gcd(nonzero).degree() == 0
        # At a=3 neither of the known roots collides with the residual.
        assert (A + 3*B).gcd(nonzero).degree() == 0
    print("Both parities: 32 derivative and collision identities")


def charpoly(H, y):
    n = H.degree()
    col = fmpz_poly([1])
    cols = []
    for _ in range(n):
        prod = (col*y) % H
        cols.append([prod[i] for i in range(n)])
        col = (col*X) % H
    return fmpz_mat(cols).charpoly()  # transpose has the same charpoly


def trace(H, y):
    n = H.degree()
    return sum(int(((X**j*y) % H)[j]) for j in range(n))


def rational_root_interval(f, a, b):
    h = fmpq_poly(f)
    assert h(fmpq(a)) * h(fmpq(b)) < 0


def recover(f, k):
    n = f.degree()
    j = (n+k-1)//k
    r = j*k
    S = trace(f, X)
    U = trace(f, C[j])
    # This replay uses an odd k and an exact integer power.
    assert k % 2 and S
    lo, hi = 0, abs(S)+1
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**k <= abs(S):
            lo = mid
        else:
            hi = mid
    T = lo if S > 0 else -lo
    assert T**k == S
    b = Fraction(T**r - U, r*T**(r-n))
    assert b.denominator == 1
    H = C[n] - T*C[n-1] + int(b)
    return S,U,T,b,H,charpoly(H, C[k]) == f


def example():
    # Construct a disguised input for testing. The recovery uses only f,k.
    n,k = 11,7
    H0 = C[n] + 2*C[n-1] - 1
    f = charpoly(H0, C[k])
    print("Input f, low to high:",list(f.coeffs()))
    assert f.factor()[1] == [(f,1)]
    S,U,T,b,H,ok = recover(f,k)
    assert ok and H == H0
    print("S, U, T, b:",S,U,T,b)
    # Galois certificate for H: degree 11 prime, mod 13 gives a
    # 7-cycle, discriminant is nonsquare. Same field by the charpoly.
    assert H.factor()[1] == [(H,1)]
    disc = int(H.discriminant())
    assert disc > 0 and isqrt(disc)**2 != disc and disc % 13
    degs = sorted(p.degree() for p,e in
                  nmod_poly(list(map(int,H.coeffs())),13).factor()[1])
    print("H degrees at 13:",degs, "discriminant:",disc)
    assert 7 in degs
    # The ten interior crossing intervals are certified by
    # signs of 2 cos(11 theta) + 4 cos(10 theta) - 1 at j*pi/10.
    assert all((4*(-1)**j-1)*(-1)**j > 2 for j in range(11))
    assert H(-3) < 0 < H(-2)
    # The ten interior x_i give ten C_7(x_i) in [-2,2].
    # Recover the last one by subtracting from S. Verify its bracket.
    rational_root_interval(f, S-20, S+20)
    assert S+20 < -2
    lo,hi = S-20,S+20
    while hi-lo > 1:
        mid = (lo+hi)//2
        if f(lo)*f(mid) < 0:
            hi = mid
        else:
            lo = mid
    print("Exterior input root isolated in", (lo,hi))
    assert (lo,hi) == (-128,-127)
    power,t,c,(angles,residue) = recognize(list(map(int,f.coeffs())),range(1,n))
    assert (power,t,c) == (7,"-2","-1")
    assert sorted(rank for rank,_,_ in angles) == list(range(2,12))
    assert residue == [1]
    print("Recognized k without a hint, all exterior-case ranks certified")
    # Deliberately change the constant coefficient only. Both traces agree.
    assert recover(f+1,k)[:-1] == (S,U,T,b,H)
    assert not recover(f+1,k)[-1]
    print("Perturbed control rejected by the full charpoly")
    # Check every k in the reconstruction range, including the first
    # multiple equal to n and the case where it is strictly larger.
    for k in range(1,n):
        j = (n+k-1)//k
        r = j*k
        assert trace(H,C[k]) == T**k
        assert trace(H,C[j*k]) == T**r - r*b*T**(r-n)
    # Test the extra low-degree terms in Section 6.3.
    R = C[7] + 5*C[3] - 2*C[2]
    y2 = R*R
    ds = [0]*15
    for j in reversed(range(1,15)):
        ds[j] = int(y2[j])
        y2 -= ds[j]*C[j]
    assert y2.degree() <= 0 and not y2[0] % 2
    ds[0] = int(y2[0])//2
    assert trace(H,R) == T**7+5*T**3-2*T**2
    assert (2*n*ds[0]+sum(ds[j]*T**j for j in range(1,15))
            - trace(H,R*R) == 14*b*T**3)
    print("All k and the low-tail identity passed")


def rational_charpoly(H, y):
    n = H.degree()
    p = fmpq_poly([1])
    cols = []
    for _ in range(n):
        r = p*y % H
        cols.append([r[i] for i in range(n)])
        p = p*X % H
    return fmpq_mat(cols).charpoly()


def quadratic_recover(f, k):
    """Odd n, even k. Extract T^2 and b/T from the rational input."""
    n = f.degree()
    assert n%2 and not k%2
    comp = f(fmpq_poly(C[k]))
    for raw,e in comp.numer().factor()[1]:
        if raw.degree() != 2*n:
            continue
        J = fmpq_poly(raw)/raw[2*n]
        if any(J[j] for j in range(1,2*n,2)):
            continue
        T2 = -J[2*n-2] - 2*n
        if T2 <= 0:
            continue
        D = J - fmpq_poly(C[n]**2) + T2*fmpq_poly(C[n-1]**2)
        ratio = D[n-1]/(2*T2)
        if D != 2*T2*ratio*fmpq_poly(C[n-1])-T2*ratio**2:
            continue
        # Even k: C_k(X)=C_(k/2)(X^2-2). Verify the full output in L.
        L = fmpq_poly([J[2*j] for j in range(n+1)])
        if rational_charpoly(L, fmpq_poly(C[k//2])(fmpq_poly(X-2))) == f:
            yield T2,ratio


def quadratic_example():
    # Independent test fixture. x=r/sqrt(2) has a genuine quadratic
    # coefficient field, and C_14(x) belongs to Q(r).
    n,k = 11,14
    a,b = 2,X
    for _ in range(n-1):
        a,b = b,X*b-2*a
    H = b-a+1
    assert H.factor()[1] == [(H,1)]
    disc = int(H.discriminant())
    assert disc > 0 and isqrt(disc)**2 != disc and disc%17
    ds = [h.degree() for h,e in nmod_poly(list(map(int,H.coeffs())),17).factor()[1]]
    assert 7 in ds
    f = rational_charpoly(fmpq_poly(H), fmpq_poly(C[7])(fmpq_poly(X**2)/2-2))
    assert f.numer().factor()[1] == [(f.numer(),1)]
    recovered = list(quadratic_recover(f,k))
    print("Second input, low to high:",list(f.numer().coeffs()))
    print("Quadratic recovery from rational composition:",recovered)
    assert recovered == [(fmpq(1,2),fmpq(1,32))]
    # Signs at j*pi/n give one interior root per interval.
    assert (2+fmpq(1,32))**2/2 < 4
    power,t,c,(angles,residue) = recognize(list(map(int,f.numer().coeffs())),[k])
    assert (power,t,c) == (14,"(1)*sqrt(1/2)","(1/32)*sqrt(1/2)")
    assert sorted(rank for rank,_,_ in angles) == list(range(1,12))
    assert residue == []
    print("All eleven quadratic-case ranks certified")


def even_quadratic_formula():
    # The even-n branch gets b from the coefficient at n, not n-1.
    n = 12
    a,b = 2,X
    for _ in range(n-1):
        a,b = b,X*b-2*a
    f = rational_charpoly(fmpq_poly(b-a+1), fmpq_poly(X**2)/2-2).numer()
    power,t,c,(angles,residue) = recognize(list(map(int,f.coeffs())),[2])
    assert (power,t,c) == (2,"(1)*sqrt(1/2)","1/64")
    assert sorted(rank for rank,_,_ in angles) == list(range(1,n+1))
    assert residue == []
    print("Even-n extraction of b and all ranks certified")


if __name__ == "__main__":
    check_fibres()
    example()
    quadratic_example()
    even_quadratic_formula()
