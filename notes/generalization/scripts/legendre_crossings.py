"""An actual rational-coefficient graph pair per index with certified errors."""

import json
import sys
from pathlib import Path
from flint import nmod_poly
from sympy.ntheory.modular import crt
from mutual_graphs import seed, sp, c
from legendre_shears import critical
from power_inversion import factor_pattern


def red(g,p):
    return nmod_poly([int(a.p)*pow(int(a.q),-1,p)%p
                      for a in reversed(g.all_coeffs())],p)


def places(u,v):
    originals = [critical(i) for i in (23,24)]
    found = {}
    for p in sp.primerange(53,2000):
        x = nmod_poly([0,1],p)
        U,V = red(u,p), red(v,p)
        pats = [factor_pattern(red(g,p)) for g in originals]
        assert all(pats)
        for s in range(1,p):
            G,H = x+s*U,x-s*U+(s*s%p)*V
            if G.degree()!=6 or H.degree()!=6:
                continue
            h = H(G)-x
            pat = factor_pattern(h)
            tag = None
            if pat == [36] and all(len(t)%2==1 for t in pats):
                tag = "full"
            if any(k in (19,23,29,31) for k in pat):
                tag = "prime"
            if tag and tag not in found:
                found[tag] = (p,s)
                print("[exact mod p]",tag,p,s,"shears",pats,"crossing",pat)
                break
        if len(found)==2:
            return list(found.values())
    raise AssertionError("insufficient squarefree witnesses")


def isolate(g,digits):
    v = [int(u) for u in g.clear_denoms()[1].all_coeffs()]
    def at(x):
        return sum(a*x**(2*(11-i)) for i,a in enumerate(v))
    r = []
    den = 10**(digits+2)
    left = 0
    for j in range(1,501):
        right = sp.Rational(j,500)
        if at(left)*at(right)<0:
            a,b = left,right
            while (b-a)*den>sp.Rational(1,4):
                z = (a+b)/2
                if at(z)*at(a)<0:
                    b = z
                else:
                    a = z
            low = int(a*den)
            r.append((sp.Rational(low-1,den),sp.Rational(low+2,den)))
        left = right
    assert len(r)==11 and all(0<a<b<1 for a,b in r)
    return r


def pair(n,digits=100):
    f,u,v = seed(n)
    moduli,residues = zip(*places(u,v))
    g = critical(n)
    intervals = isolate(g,digits)
    assert all(intervals[j][1]<intervals[j+1][0] for j in range(10))
    margin = min(abs(6*f.eval(x**2/16)) for ab in intervals for x in ab)
    k = 570
    while True:
        a = int(crt(moduli, [s*pow(2,k,p) for p,s in zip(moduli,residues)])[0])
        val = sp.Rational(a,2**k)
        if 2**11*val < margin and val < sp.Rational(1,2**320):
            break
        k += 50
    X = sp.Poly(c,c,domain=sp.QQ)
    G,H = X+val*u,X-val*u+val**2*v
    P = H.compose(G)-X
    assert len(P.terms())==37 and P.degree()==36
    for p,s in zip(moduli,residues):
        assert (a-s*pow(2,k,p))%p==0
    for lo,hi in intervals:
        assert hi-lo < sp.Rational(1,10**digits)
        assert g.eval(lo*lo)*g.eval(hi*hi) < 0
        assert P.eval(lo*lo/16)*P.eval(hi*hi/16) < 0
    print("[exact] index",n,"s =",a,"/ 2^",k,
          "support 0..36, 11 certified errors < 10^-",digits)
    print("largest shear common interval",intervals[-1])
    def decimal(x):
        scale = 10**(digits+2)
        assert int(x*scale)==x*scale
        return "0."+str(int(x*scale)).zfill(digits+2)
    def coeffs(A):
        return [str(A.nth(j)) for j in range(7)]
    return {"n":n, "s":str(val), "U":coeffs(u), "V":coeffs(v),
            "positive_shear_intervals":[[decimal(a),decimal(b)] for a,b in intervals]}


def verify_data(saved):
    """Check the exported intervals directly against both equations."""
    x = sp.Poly(c,c,domain=sp.QQ)
    for row in saved["graphs"]:
        def read(key):
            return sp.Poly.from_list([sp.Rational(q) for q in reversed(row[key])],c,domain=sp.QQ)
        s = sp.Rational(row["s"])
        u,v = read("U"),read("V")
        G,H = x+s*u,x-s*u+s**2*v
        F = H.compose(G)-x
        A = sp.Poly(sp.diff(sp.legendre(row["n"],c),c),c,domain=sp.QQ)
        assert F.degree()==36 and len(row["positive_shear_intervals"])==11
        last = 0
        for limits in row["positive_shear_intervals"]:
            a,b = map(sp.Rational,limits)
            assert last<a<b<1 and (b-a)*10**102==3
            assert A.eval(a)*A.eval(b)<0
            assert F.eval(a*a/16)*F.eval(b*b/16)<0
            last=b


if __name__=="__main__":
    out = Path(__file__).resolve().parent.parent/"shear-crossings.json"
    if "--check" not in sys.argv:
        data = {"status":"Certified approximations. The graph crossings are not the exact critical points.",
                "coefficients":"U and V list exact rationals in ascending powers 0 through 6.",
                "graphs":[pair(n) for n in (23,24)],
                "equations":["Y = X + s U(X)", "X = Y - s U(Y) + s^2 V(Y)"],
                "reading":"Keep 0 < X < 1/16. Each interval contains one 4 sqrt(X) and one zero of P_n'. Negate for the negative shears. For n = 24 also include the exact zero.",
                "absolute_error_bound":"3/10^102",
                "source":"MUTUAL-GRAPHS.md section 4"}
        if "--export" in sys.argv:
            out.write_text(json.dumps(data,indent=2)+"\n",encoding="utf8")
    if "--export" in sys.argv or "--check" in sys.argv:
        verify_data(json.loads(out.read_text(encoding="utf8")))
        print("[exact] 22 intervals checked against the derivative and graph pair")
