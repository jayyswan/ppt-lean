"""Recognize the power presentation in Wall-Real-Fibre §§6-7.

Requires python-flint. Input integer coefficients go CONSTANT FIRST.
Example (PowerShell or a POSIX shell):
python RECOGNIZE_real_fibre.py --k 7 1115 -4519 3844 5179 -7632 -1617 4732 -12 -1266 45 128 1

A hit prints the sine equations, certified rational angle crops (radians),
and input-root ranks in increasing order. The algebraic roots themselves
are never used as settings. A miss is only for the tested k values and
shapes. Completeness assumes the group and signature in Section 6.1.
"""
import argparse
from flint import arb, ctx, fmpz_poly, fmpq, fmpq_poly, fmpq_mat


Z = fmpz_poly([0, 1])
Q = fmpq_poly([0, 1])


def C(k, x):
    a, b = 2, x
    for _ in range(1, k):
        a, b = b, x*b-a
    return b if k else a


def multiplication_charpoly(H, y):
    n = H.degree()
    g = fmpq_poly([1])
    cols = []
    for _ in range(n):
        r = g*y % H
        cols.append([r[i] for i in range(n)])
        g = g*Q % H
    return fmpq_mat(cols).charpoly()


def candidates(f0, k):
    """Yield (raw,s,T,b), using coefficient pairs c,d for c+d*sqrt(s)."""
    n = f0.degree()
    f = fmpq_poly(f0)/f0[n]
    cn, cp = C(n,Q), C(n-1,Q)
    for raw, _ in f0(C(k,Z)).factor()[1]:
        if raw.degree() not in (n,2*n):
            continue
        J = fmpq_poly(raw)/raw[raw.degree()]
        if J.degree() == n:
            T = -J[n-1]
            rem = J-cn+T*cp
            if rem.degree() > 0:
                continue
            if multiplication_charpoly(J,C(k,Q)) != f:
                continue
            yield raw, fmpq(1), (T,0), (rem[0],0)
        elif k % 2 == 0 and not any(J[i] for i in range(1,2*n,2)):
            s = -J[2*n-2]-2*n
            if s <= 0:
                continue
            D = J-cn*cn+s*cp*cp
            if n%2:
                d = D[n-1]/(2*s)
                if D != 2*s*d*cp-s*d*d:
                    continue
                b = (0,d)
            else:
                d = D[n]/2
                if D != 2*d*cn+d*d:
                    continue
                b = (d,0)
            L = fmpq_poly([J[2*j] for j in range(n+1)])
            if multiplication_charpoly(L,C(k//2,Q-2)) != f:
                continue
            yield raw, s, (0,1), b


def text_value(pair,s):
    c,d = pair
    return str(c) if d == 0 else f"({d})*sqrt({s})"


def isolate(raw,s,T,b,n,k):
    """Return certified labelled crops. Retry if the current balls overlap."""
    root = arb(s).sqrt()
    t = T[0] + T[1]*root
    B = b[0] + b[1]*root
    xs = []
    for z,e in raw.complex_roots():
        if e != 1 or not z.imag.contains(0):
            return False
        if z.imag != 0:
            return None
        x = z.real
        if raw.degree() == 2*n:
            # J=H_+ H_-. Isolated J roots are simple. Decide which
            # factor has this zero by excluding the other one.
            a,c = C(n,x)+b[0], root*(b[1]-C(n-1,x))
            if not (a+c).contains(0):
                continue
            if (a-c).contains(0):
                return None
        if not (C(n,x)-t*C(n-1,x)+B).contains(0):
            raise ArithmeticError("inconsistent exact and interval tests")
        xs.append(x)
    if len(xs) != n:
        raise ArithmeticError("wrong number of real slots")
    output = sorted(((C(k,x),x) for x in xs),key=lambda a:a[0])
    if any(not (p[0]<q[0]) for p,q in zip(output,output[1:])):
        return None
    angles, residual = [], []
    for rank,(_,x) in enumerate(output,1):
        if -2 < x < 2:
            angles.append(((x/2).acos(),rank))
        elif x < -2 or x > 2:
            residual.append(rank)
        else:
            return None
    angles.sort(key=lambda a:a[0])
    assert len(residual) <= 3
    crops = []
    for j,(theta,rank) in enumerate(angles):
        prev = angles[j-1][0] if j else arb(0)
        after = angles[j+1][0] if j+1 < len(angles) else arb.pi()
        if not prev < theta < after:
            return None
        D = 10**6
        while D.bit_length() < ctx.prec//2:
            p = int((D*(prev+theta)/2).mid().floor().unique_fmpz())
            q = int((D*(theta+after)/2).mid().floor().unique_fmpz())
            if prev < arb(p)/D < theta < arb(q)/D < after:
                crops.append((rank, fmpq(p,D), fmpq(q,D)))
                break
            D *= 10
        else:
            return None
    return crops,residual


def recognize(coefficients, powers):
    f = fmpz_poly(coefficients)
    n = f.degree()
    if n < 5 or n != len(coefficients)-1 or f.factor()[1] != [(f,1)]:
        raise ValueError("Use a primitive irreducible polynomial of degree >=5 with positive leading coefficient.")
    for k in powers:
        if k <= 0:
            raise ValueError("k must be positive")
        for raw,s,T,b in candidates(f,k):
            old = ctx.prec
            try:
                ctx.prec = max(160,3*(n+k))
                data = isolate(raw,s,T,b,n,k)
                while data is None:
                    ctx.prec *= 2
                    data = isolate(raw,s,T,b,n,k)
            finally:
                ctx.prec = old
            if data is False:
                continue
            return k,text_value(T,s),text_value(b,s),data
    return None


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--k",type=int,help="One exponent. Default tests 1 through n-1.")
    parser.add_argument("coefficients",nargs="+",type=int)
    args = parser.parse_args()
    n = len(args.coefficients)-1
    powers = [args.k] if args.k is not None else range(1,n)
    hit = recognize(args.coefficients,powers)
    if hit is None:
        print("No verified totally real presentation for the tested powers.")
    else:
        k,T,b,(crops,remaining) = hit
        print(f"k={k}, T={T}, b={b}")
        print(f"Cross 2*cos({n}*theta) with 2*({T})*cos({n-1}*theta)-({b}).")
        print("Use radians. Ranks are one-based in increasing order of the input roots.")
        for rank,lo,hi in crops:
            print(f"Root {rank}: crop [{lo},{hi}], read 2*cos({k}*theta).")
        if remaining:
            print("Divide the input polynomial by all the linear factors just read.")
            print(f"Solve the residual degree-{len(remaining)} polynomial for ranks {remaining} in order.")
