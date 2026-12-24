\\ AUDIT_es_rootno.gp -- audit of Elliptic Shifts Theorem 1, §1 (root-number bookkeeping), 2026-12-23.
\\ Run (PARI/GP 2.15):  gp -q -f AUDIT_es_rootno.gp < /dev/null > AUDIT_es_rootno.out
\\
\\ Purpose (AGENTS §5.2, first bullet: check of a step in a written proof).  Wall-Elliptic-Shifts.md §1
\\ claims that the four twists d = m q (m | l0*l1, d = 1 mod 8 and mod every odd bad prime of E outside m,
\\ q a new prime) change (w(E/Q), w(E/K)) by (#m, sum of g_l) in F_2^2 -- (1,n), (1,n-1), (0,1), (0,0)
\\ for l0 totally split and l1 of transposition type, or more generally for l0 of even and l1 of odd
\\ Frobenius -- so that exactly one twist has (w(E_d/Q), w(E_d/K)) = (-1,+1).
\\ PARI's root-number routines (independent of the note's local formulas) are compared with that
\\ prediction: over Q globally and place by place; over K globally (PARI 2.15 has no local root numbers
\\ over number fields), plus Kodaira types above the twisting primes.  Totally real S_9 and S_10 fields,
\\ integral b and b with a denominator.  One example cannot prove the theorem; a mismatch would refute a
\\ step.  The rank statements themselves are NOT tested (they need finiteness of Sha).

cyc(f,p) = vecsort(apply(poldegree, factormod(f,p)[,1]~));
transp(n) = concat(vector(n-2,i,1),[2]);

\\ S_n certificate: n-cycle, (n-1,1), transposition  =>  2-transitive with a transposition  =>  S_n
snCert(f) =
{
  my(n = poldegree(f), D = poldisc(f)*pollead(f), a = 0, b = 0, c = 0);
  forprime(p = 3, 10^6, if(D % p == 0, next);
    my(t = cyc(f,p));
    if(!a && t == [n], a = p);
    if(!b && t == vecsort([1,n-1]), b = p);
    if(!c && t == transp(n), c = p);
    if(a && b && c, return([a,b,c])));
  error("no S_n certificate");
}

\\ mode "id": totally split; "tr": transposition; "even"/"odd": parity of the Frobenius permutation
findPrime(f, mode, avoid) =
{
  my(n = poldegree(f), D = poldisc(f)*pollead(f), t);
  forprime(p = 5, 10^7, if(D % p == 0 || setsearch(avoid, p), next);
    t = cyc(f,p);
    if(mode == "id" && t == vector(n, i, 1), return(p));
    if(mode == "tr" && t == transp(n), return(p));
    if(mode == "even" && (n - #t) % 2 == 0, return(p));
    if(mode == "odd" && (n - #t) % 2 == 1, return(p)));
  error("pattern not found");
}

oddBadPrimes(E) = select(p -> p > 2, factor(ellglobalred(E)[1])[,1]~);

\\ smallest prime q = m^{-1} mod M, M = 8 * (odd bad primes of E outside S), q > 3, q unramified in K, q not in avoid
findq(m, S, bad, f, avoid) =
{
  my(M = 8, r, q, D = poldisc(f)*pollead(f));
  for(i = 1, #bad, if(!setsearch(S, bad[i]), M *= bad[i]));
  r = lift(Mod(1, M)/m); q = r;
  while(1, if(q > 3 && isprime(q) && D % q && !setsearch(avoid, q), return([q, M])); q += M);
}

ok = 1;
check(cond, msg) = if(!cond, ok = 0; print("   FAIL: ", msg));

runField(f, den, m0, m1) =
{
  my(n = poldegree(f), nf = nfinit(f), cert, l0, l1, b, E, EK, wQ, wK, bad, g, subsets, hits = List(), selected = 0, R);
  check(polisirreducible(f), "irreducible");
  check(polsturm(f) == n, "totally real");
  cert = snCert(f);
  l0 = findPrime(f, m0, []);
  l1 = findPrime(f, m1, [l0]);
  \\ den = 1: integral b = l0*l1;  den = 0: b = l0*l1/p with p the least prime >= 7 outside {l0, l1}
  if(den == 0, den = 7; while(den == l0 || den == l1, den = nextprime(den + 1)));
  b = l0*l1/den;
  if(!(b > 1 && valuation(b, l0) > 0 && valuation(b, l1) > 0), error("setup: b must be > 1 with v_l0(b), v_l1(b) > 0"));
  E  = ellinit([0, 1+b, 0, b, 0]);
  EK = ellinit([0, 1+b, 0, b, 0], nf);
  wQ = ellrootno(E); wK = ellrootno(EK);
  bad = oddBadPrimes(E);
  g = Map(); mapput(g, l0, #idealprimedec(nf, l0)); mapput(g, l1, #idealprimedec(nf, l1));
  print("f = ", f);
  print("  n = ", n, ", totally real, S_n certificate primes (n-cycle, (n-1,1), transposition) = ", cert);
  print("  l0 = ", l0, " [", m0, ", cycle type ", cyc(f,l0), ", g = ", mapget(g,l0), "],  l1 = ", l1, " [", m1,
        ", cycle type ", cyc(f,l1), ", g = ", mapget(g,l1), "],  b = ", b);
  print("  conductor(E) = ", factor(ellglobalred(E)[1]));
  print("  E at l0, l1 over Q: Kodaira codes ", [elllocalred(E, l0)[2], elllocalred(E, l1)[2]],
        " (I_v = v+4), local root numbers ", [ellrootno(E, l0), ellrootno(E, l1)], " (split = -1)");
  check(ellrootno(E, l0) == -1 && ellrootno(E, l1) == -1, "split multiplicative at l0, l1 over Q");
  check(mapget(g,l0) % 2 == n % 2 && mapget(g,l1) % 2 == (n-1) % 2, "g parities n, n-1");
  print("  w(E/Q) = ", wQ, ",  w(E/K) = ", wK);
  subsets = [[], [l0], [l1], [l0, l1]];
  foreach(subsets, S,
    my(m = prod(i = 1, #S, S[i]), qM, q, d, Ed, EdK, wQd, wKd, pQ, pK, sg = 0, others, kods = List());
    qM = findq(m, Set(S), bad, f, Set([l0, l1])); q = qM[1]; d = m*q;
    check(d % 8 == 1, "d = 1 mod 8");
    foreach(bad, p, if(!setsearch(Set(S), p), check(d % p == 1, Str("d = 1 mod ", p))));
    Ed  = ellinit([0, d*(1+b), 0, d^2*b, 0]);
    EdK = ellinit([0, d*(1+b), 0, d^2*b, 0], nf);
    wQd = ellrootno(Ed); wKd = ellrootno(EdK);
    for(i = 1, #S, sg += mapget(g, S[i]));
    pQ = wQ*(-1)^#S; pK = wK*(-1)^sg;
    print("  twist S = ", S, ": q = ", q, ", d = ", d, ";  (w(E_d/Q), w(E_d/K)) = (", wQd, ", ", wKd,
          ")  predicted (", pQ, ", ", pK, "),  change vector (", #S % 2, ", ", sg % 2, ")");
    check(wQd == pQ && wKd == pK, "global root numbers match the prediction (3)");
    \\ over Q, place by place: new local sign (-1/l) at the twisting primes, unchanged at all other bad places
    foreach(concat(S, [q]), l, check(ellrootno(Ed, l) == kronecker(-1, l), Str("local sign over Q at ", l)));
    others = setminus(Set(concat([2], factor(ellglobalred(E)[1])[,1]~)), Set(S));
    foreach(others, p, check(ellrootno(Ed, p) == ellrootno(E, p), Str("unchanged local sign over Q at ", p)));
    \\ over K: Kodaira types above the twisting primes (I*_v code -4-v, I0* code -1)
    foreach(concat(S, [q]), l,
      foreach(idealprimedec(nf, l), pr, listput(kods, elllocalred(EdK, pr)[2])));
    print("     Kodaira codes of E_d over K above the twisting primes: ", Set(Vec(kods)));
    foreach(S, l, foreach(idealprimedec(nf, l), pr,
      check(elllocalred(EdK, pr)[2] == -4 - 2*valuation(b, l), "type I*_{2v(b)} above l")));
    foreach(idealprimedec(nf, q), pr, check(elllocalred(EdK, pr)[2] == -1, "type I0* above q"));
    listput(hits, [wQd, wKd]);
    if(wQd == -1 && wKd == 1, selected = [S, d, Ed]));
  check(#Set(Vec(hits)) == 4, "all four sign patterns occur");
  check(selected != 0, "a twist with (w_Q, w_K) = (-1, +1) exists");
  print("  sign patterns realised: ", Set(Vec(hits)), ";  selected twist S = ", selected[1], ", d = ", selected[2]);
  \\ instance side check, not part of the proof: PARI 2-descent for the selected twist over Q.  PARI's lower
  \\ bound r uses C = T + R + S with S (2-rank of Sha) taken even, i.e. it is itself a parity statement;
  \\ only explicit points (last entry) give an unconditional lower bound.
  R = iferr(alarm(120, ellrank(selected[3])), err, 0);
  if(type(R) == "t_VEC",
    print("  ellrank(E_d/Q), selected twist: [r, R, s] = ", R[1..3], ", explicit independent points: ", #R[4]);
    foreach(R[4], P, check(ellisoncurve(selected[3], P), "point on curve")),
    print("  ellrank skipped (time limit)"));
}

print("== Elliptic Shifts §1 root-number bookkeeping audit ==");
f9  = prod(i = 0, 8, x - i) + 1;
f10 = prod(i = 0, 9, x - i) + x + 13;
runField(f9, 1, "id", "tr");
runField(f9, 0, "id", "tr");
runField(f9, 1, "even", "odd");
runField(f9, 0, "even", "odd");
runField(f10, 1, "even", "tr");
runField(f10, 0, "even", "odd");
runField(f10, 1, "even", "odd");
print(if(ok, "ALL CHECKS PASSED", "SOME CHECK FAILED"));
