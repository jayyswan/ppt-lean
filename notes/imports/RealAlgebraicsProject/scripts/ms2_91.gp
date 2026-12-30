\\ ms2_91.gp (session 91): illustration of the minimal-signature lemma S91.1 on the primary PSL(2,8) r = 9 test nonic.
\\ beta = eps - (x - a)^2 is positive at one root alpha_1 and negative at the other 8; then E' = K(sqrt(beta)) has
\\ degree 18 and exactly 2 real embeddings, and q(x^2) (q = charpoly of beta) is its defining polynomial.
\\ Run: gp -q ms2_91.gp
f = x^9 - 3*x^8 - 12000*x^7 - 295072*x^6 + 27805575*x^5 + 1157871573*x^4 + 7683210630*x^3 - 82305140040*x^2 - 848281897593*x - 1186350537195;
print("f: real roots ", polsturm(f), ", Galois group ", polgalois(f));
r = vecsort(real(polroots(f)));
print("roots: ", apply(z->round(z*1000)/1000.0, r));
\\ pick the root alpha_1 with the largest gap to its neighbours
gaps = vector(9, i, min(if(i>1, r[i]-r[i-1], 10^9), if(i<9, r[i+1]-r[i], 10^9)));
i1 = 1; for(i=2,9, if(gaps[i] > gaps[i1], i1 = i));
a = round(r[i1]); g = gaps[i1]; eps = floor((g/2)^2);
print("alpha_1 ~ ", r[i1], "  a = ", a, "  eps = ", eps, "  (alpha_1 - a)^2 = ", (r[i1]-a)^2);
beta = eps - (x - a)^2;
signs = vector(9, j, sign(subst(beta, x, r[j])));
print("signs of beta at the 9 real embeddings: ", signs);
q = charpoly(Mod(beta, f));
print("q irreducible: ", polisirreducible(q), ", real roots of q: ", polsturm(q), ", positive ones: ", polsturm(q, [0, +oo]));
g18 = subst(q, x, x^2);
print("q(x^2): degree ", poldegree(g18), ", real roots ", polsturm(g18), ", irreducible ", polisirreducible(g18), ", squarefree ", issquarefree(g18));
print("polredabs(q(x^2)) = ", polredabs(g18));
quit
