"""Generate Singular input for the sine settings variety W_N(p,q).

W_N = {(S, z_1..z_N) : z_i are N (ordered, with multiplicity) roots of
F_S(z) = a z^{2p} + c z^{p+q} + e z^p + d z^{p-q} + b}, cut out by the
divided differences G_k = F[z_1..z_k] = sum_m c_m h_{m-k+1}(z_1..z_k).
Usage: python3 WALL_sine_settings_gen.py p q N chart > file.sing
chart: 'a' (a=1, affine z) -- the main chart.
Then the script asks Singular for the dimension of the singular locus
(Jacobian criterion) and its minimal associated primes.
"""
import sys
from itertools import combinations_with_replacement as cwr

def h(m, xs):
    if m < 0:
        return "0"
    if m == 0:
        return "1"
    terms = []
    for comb in cwr(xs, m):
        terms.append("*".join(comb))
    return "(" + "+".join(terms) + ")"

def main():
    p, q, N = map(int, sys.argv[1:4])
    zs = [f"z{i}" for i in range(1, N + 1)]
    coeff = {2 * p: "1", p + q: "c", p: "e", p - q: "d", 0: "b"}
    gens = []
    for k in range(1, N + 1):
        xs = zs[:k]
        parts = []
        for m, cm in coeff.items():
            hm = h(m - k + 1, xs)
            if hm != "0":
                parts.append(f"{cm}*{hm}")
        gens.append("+".join(parts))
    print(f"ring r = 0,(b,c,d,e,{','.join(zs)}),dp;")
    print("option(redSB);")
    print("ideal I = " + ",\n".join(gens) + ";")
    print("int t = timer;")
    print("ideal J = I + minor(jacob(I), %d);" % N)
    print("ideal SJ = std(J);")
    print('"dim W (affine chart a=1):"; dim(std(I));')
    print('"dim singular locus:"; dim(SJ);')
    print("LIB \"primdec.lib\";")
    print("list L = minAssGTZ(J);")
    print('"components:"; size(L);')
    print("int i; for(i=1;i<=size(L);i++){ \"--- comp\", i, \" dim \", dim(std(L[i])); L[i]; }")
    print("quit;")

main()
