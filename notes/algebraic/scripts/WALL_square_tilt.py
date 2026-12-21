"""Exact control for Wall-Square-Sections.md section 8. Run with Python -B."""
from itertools import combinations
from math import prod
import json
from WALL_square_sections import (Z, X, P, QX, B, M, ONE, ZERO, HERE, Q, conic, mod,
    mq_norm, nmod_mat, certify_SN, windows, invert, y_bounds, rational_lift)


def tilted(a,scale,tilt=1):
    # Multiply (9) by b_max^2 P on the five-slot cover.
    u = [v*(B[-1]//b) for v,b in zip(a,B)]
    c = B[-1]**2*scale
    t = {0:2*c*P,16:ZERO}
    for i in range(4):
        t[0] += (c*a[i]**2 + X*u[i]**2)*(P//QX[i])
        t[1<<i] = -3*c*a[i]*(P//QX[i])
        t[16] -= tilt*B[-1]*u[i]*a[i]*(P//QX[i])
    for i,j in combinations(range(4),2):
        ij = (1<<i)+(1<<j)
        v = P//(QX[i]*QX[j])
        t[ij] = 2*(c*a[i]*a[j]+X*u[i]*u[j])*v
        t[16+ij] = -tilt*B[-1]*(a[i]*u[j]+a[j]*u[i])*v
    n = mq_norm(t,5,QX+[X],ZERO)
    return n//n.content()


def recover(g):
    gm = mod(g)
    assert gm.degree()==128 and gm.gcd(gm.derivative())==1
    x,one = mod(X),mod(ONE)
    w = []
    for b in B+[0]:
        _,factors = g(X**2-b).factor()
        assert len(factors)==2 and all(e==1 and t.degree()==128 for t,e in factors)
        h = factors[0][0]
        v = -Z(h.coeffs()[0::2])(X+b)
        d = Z(h.coeffs()[1::2])(X+b)
        assert d!=0 and (v**2-(X+b)*d**2)%g==0
        w.append(mod(v)*invert(mod(d),gm)%gm)
    print("five factor lifts verified",flush=True)
    def matrix(cols):
        return nmod_mat([[int(y[i]) for y in cols] for i in range(128)],M)
    blocks = [[] for _ in range(6)]
    for mask in range(32):
        u = prod((w[i] for i in range(5) if mask>>i&1), start=one)%gm
        size = mask.bit_count()
        for j in range((8-size)//2+1):
            blocks[size].append(u*x**j%gm)
    low,full = sum(blocks[:3],[]),sum(blocks,[])
    print("size <=2 and full ranks",len(low),matrix(low).rank(),len(full),matrix(full).rank(),flush=True)
    assert matrix(low).rank()==len(low) and matrix(full).rank()==len(full)-1
    z = [invert(u,gm) for u in w[:4]]
    s = w[-1]
    cols = [one]+z+[u*u%gm for u in z]
    for i,j in combinations(range(4),2):
        u = z[i]*z[j]%gm
        cols.extend([u,x*u%gm])
    cols.extend(s*u*u%gm for u in z)
    cols.extend(s*z[i]*z[j]%gm for i,j in combinations(range(4),2))
    kernel,n = matrix(cols).nullspace()
    assert n==1
    row = [int(kernel[i,0]/kernel[0,0]) for i in range(len(cols))]
    d = [v*pow(aa,-2,M)%M for v,aa in zip(row[5:9],row[1:5])]
    delta = (d[1]-d[0])*pow(1-pow(B[1],-1,M),-1,M)%M
    c0 = (1-delta*sum((u*pow(b,-1,M))**2 for u,b in zip(row[1:5],B)))%M
    a = [-Q(2,3)*rational_lift(v*pow(c0,-1,M)) for v in row[1:5]]
    beta,delta0 = rational_lift((d[0]+delta)*c0),rational_lift(delta*c0)
    scale = beta/delta0
    assert beta==Q(2,9) and all(v.denominator==1 for v in a+[scale])
    a,scale = list(map(int,a)),int(scale)
    # s changes sign freely. Recover the tilt from one triple coefficient.
    tilt = rational_lift(-row[25]*pow(delta*row[1]*row[2]*(1+pow(B[1],-1,M)),-1,M))
    assert abs(tilt)==1
    assert tilted(a,scale,int(tilt))==g
    print("recovered",a,scale,tilt,flush=True)
    return list(map(abs,a)),scale


def main():
    a = [6**(5+i)//3 for i in range(4)]
    scale = 60000000
    g = tilted(a,scale)
    assert tilted(a,scale,0)==conic(a,scale)**2
    assert g.degree()==128
    sn = certify_SN(g,128)
    print(sn,flush=True)
    assert len(sn)==3
    weights,sc = recover(g)
    assert (weights,sc)==(a,scale)
    out = windows(weights,sc)
    bound = sum(Q(v,b) for v,b in zip(weights,B))
    assert (bound**2+2*bound)/sc < Q(3,16) and bound/sc < Q(1,10)
    # With |X0|/sc<1/10 the tilted expression is positive at Y>=3
    # and Y<=1/2. At 5/4<Y<7/4 it is negative for either sign of s.
    for row in out['arcs']:
        w = [v*e for v,e in zip(weights,row["signs"])]
        for key in ("x_left","x_right"):
            lo,hi = y_bounds(Q(row[key]),w)
            if Q(5,4)<lo and hi<Q(7,4):
                continue
            assert hi<Q(1,2) or lo>3
    out.update(tilt=1, shifts=B+[0], signs_of_s_for_each_arc=[-1,1],
        coefficient_order="constant first",polynomial=[str(x) for x in g.coeffs()],frobenius=sn)
    (HERE/"WALL_square_tilt_out.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8")
    print("128 tilted intersections verified.")


if __name__=="__main__":
    main()
