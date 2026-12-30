"""Real projective points of the four-coordinate changes."""

import numpy as np
import scipy.optimize as so
import mpmath as mp
from math import prod, factorial
from legendre_shears import critical, c, sp
from shear_sections import mon
from flint import fmpq, fmpq_mat


def probe(n,kind):
    f = critical(n)
    x = np.array([float(y) for y in f.nroots(n=20)])
    if kind=="quartic":
        M = np.column_stack([x**j-np.mean(x**j) for j in range(1,5)])
    if kind=="padded":
        M = np.column_stack([x,x**2,x**3,x**0])
        M = np.vstack([M,-M.sum(0)])
    if kind=="weights":
        w = 1/np.array([float(f.diff().eval(float(y))) for y in x])
        M = np.column_stack([w*x**j for j in range(4)])
    A,R = np.linalg.qr(M)
    def eq(t):
        z = A@t
        return np.array([t@t-1, np.sum(z**3), np.sum(z**5)*4,np.sum(z**7)*16])
    def jac(t):
        z = A@t
        return np.vstack([2*t,3*z**2@A,20*z**4@A,112*z**6@A])
    rng = np.random.default_rng(762)
    found = []
    for i in range(700):
        a = rng.normal(size=4)
        r = so.root(eq,a/np.linalg.norm(a),jac=jac,tol=1.e-11)
        t = r.x
        if max(abs(eq(t)))<1.e-11 and all(abs(t@b)<1-1e-10 for b in found):
            found.append(t)
        if len(found)>=6:
            break
    print("[numerical]",n,kind,len(found),"after",i+1)
    return [np.linalg.solve(R,t) for t in found]


def rational(x):
    return fmpq(int(x.p),int(x.q))


def exact(n,kind):
    f = critical(n)
    # Multiplication matrix at x in the power basis.
    X = fmpq_mat(11,11)
    for i in range(11):
        X[i,10] = -rational(f.nth(i))
        if i:
            X[i,i-1] = 1
    I = fmpq_mat(11,11)
    for i in range(11):
        I[i,i] = 1
    def tr(A):
        return sum(A[i,i] for i in range(11))
    if kind=="quartic":
        B = [X,X**2,X**3,X**4]
        B = [a*11-I*tr(a) for a in B]
    elif kind=="padded":
        B = [X,X**2,X**3,I]
    else:
        W = sum((X**i*rational(f.diff().nth(i)) for i in range(11)),0*I).inv()
        B = [W,W*X,W*X**2,W*X**3]
    tail = [-tr(a) for a in B]
    assert kind=="padded" or not any(tail)
    powers = [[a**i for i in range(8)] for a in B]
    result = []
    for d in (3,5,7):
        eq = []
        for e in mon(d):
            val = tr(prod((P[i] for P,i in zip(powers,e)),start=I))
            val += prod(v**j for v,j in zip(tail,e))
            val *= factorial(d)//prod(factorial(i) for i in e)
            eq.append((val,e))
        result.append(eq)
    return result


def evaluate(eqs,y):
    pw = [[t**i for i in range(8)] for t in y]
    def term(e,j):
        return prod(P[i-int(k==j)] for k,(P,i) in enumerate(zip(pw,e)))
    value = [sum(v*term(e,-1) for v,e in f) for f in eqs]
    J = [[sum(v*e[j]*term(e,j) for v,e in f if e[j]) for j in range(3)] for f in eqs]
    return value,J


def certify(roots,eqs):
    # Same projective chart throughout. The linear combination chosen below
    # keeps the denominators moderate for all the numerical seeds.
    mp.mp.dps = 100
    def floatmp(q):
        return mp.mpf(int(q.p))/int(q.q)
    mq = [[(floatmp(a),e) for a,e in f] for f in eqs]
    boxes = []
    for r in roots:
        if abs(r[-1]) < 1.e-10*np.max(abs(r)):
            continue
        y = [mp.mpf(t) for t in r/r[-1]]
        for _ in range(9):
            v,J = evaluate(mq,y)
            step = mp.lu_solve(mp.matrix(J),mp.matrix(v))
            y = [y[i]-step[i] for i in range(3)]+[mp.mpf(1)]
        scale = 10**80
        t = [fmpq(int(mp.nint(u*scale)),scale) for u in y]
        v,J = evaluate(eqs,t)
        A = fmpq_mat(J).inv()
        rho = fmpq(1,10**42)
        defect = A*fmpq_mat([[z] for z in v])
        assert max(abs(defect[i,0]) for i in range(3)) < rho/2
        # Hessian norm on the entire box, bounded by absolute coefficients.
        B = 1+max(map(abs,t))
        L = [sum(abs(a)*d*(d-1)*B**(d-2) for a,e in f)
             for f,d in zip(eqs,(3,5,7))]
        assert rho*max(sum(abs(A[i,j])*L[j] for j in range(3))
                       for i in range(3)) < fmpq(1,2)
        assert all(max(abs(u-v) for u,v in zip(t,q))>2*rho for q in boxes)
        boxes.append(t)
    assert len(boxes)>=5
    print("[exact] disjoint real projective boxes",len(boxes))


if __name__=="__main__":
    for n in (23,24):
        for kind in ("quartic","padded","weights"):
            certify(probe(n,kind),exact(n,kind))
