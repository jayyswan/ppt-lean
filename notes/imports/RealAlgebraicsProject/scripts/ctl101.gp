\\ ctl101.gp: control for the Dedekind S_n test of gen101.gp: a PSL(2,8) nonic (Start here test polynomial) and an A_9 trinomial must not pass.
pat(f, p) = my(F = factormod(f, p)[,1]); vecsort(vector(#F, i, poldegree(F[i])));
snTest(f, B = 20000) = {
  f = f / content(f); my(n = poldegree(f), d = poldisc(f) * pollead(f), a = 0, b = 0, c = 0);
  forprime(p = 3, B, if(d % p == 0, next); my(v = pat(f, p));
    if(!a && #v == 1, a = p); if(!b && #v == 2 && v[1] == 1 && v[2] == n - 1, b = p);
    if(!c && #select(x -> x == 2, v) == 1 && #select(x -> x % 2 == 0, v) == 1, c = p); if(a && b && c, break));
  if(a && b && c, "S_n", Str("not shown S_n ", [a, b, c]));
}
f = x^9 - 3*x^8 - 12000*x^7 - 295072*x^6 + 27805575*x^5 + 1157871573*x^4 + 7683210630*x^3 - 82305140040*x^2 - 848281897593*x - 1186350537195;
print("PSL(2,8) control: ", polgalois(f)[4], " -> ", snTest(f));
g = x^9 - 9*x + 8; \\ placeholder; find an A_9 trinomial by search below
forstep(b = 1, 200, 1, my(h = x^9 + 9*x + b); if(polisirreducible(h) && issquare(poldisc(h)), print("A_9 control x^9+9x+", b, ": ", polgalois(h)[4], " -> ", snTest(h)); break));
print("S_9 control x^9+3x+5: ", snTest(x^9 + 3*x + 5));
quit
