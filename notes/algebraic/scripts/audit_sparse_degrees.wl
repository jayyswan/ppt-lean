(* Audit of codex sparse-degrees.md §§2-5: the explicit identities and counts.
   Backend: Wolfram Language. Each line prints True (or a list of Trues / 2s). *)

(* §3: v_p(C(d, p^a)) = 0 when v_p(d) = a (Lucas), and [S_{p^a} : Sylow] is prime to p *)
AllTrue[Flatten[Table[If[IntegerExponent[d, p] == a, Mod[Binomial[d, p^a], p] != 0, True],
  {p, {2, 3, 5, 7}}, {a, 1, 3}, {d, 1, 400}]], TrueQ]
AllTrue[Flatten[Table[Mod[(p^a)!/p^IntegerExponent[(p^a)!, p], p] != 0,
  {p, {2, 3, 5}}, {a, 1, 4}]], TrueQ]

(* §5 Kummer point: N(X^2 - w^2) = X^(2p) - w^(2p) over the p conjugates zeta^k w *)
Table[FullSimplify[Expand[Product[x^2 - (Exp[2 Pi I k/p] w)^2, {k, 0, p - 1}]] == x^(2 p) - w^(2 p)],
  {p, {3, 5, 11}}]

(* §5 rescaling: X = kappa Y, kappa = -b/a, turns X^(2p)+aX+b into Y^(2p) - uY + u, u = a^(2p)/b^(2p-1) *)
Table[Simplify[Together[((k y)^(2 p) + a k y + b)/k^(2 p) /. k -> -b/a] -
  (y^(2 p) - u y + u) /. u -> a^(2 p)/b^(2 p - 1)] === 0, {p, {3, 5, 7}}]

(* §5 base point of the real patch: X^(2p) - X - 1 has exactly 2 real roots *)
Table[CountRoots[x^(2 p) - x - 1, x], {p, {3, 5, 7, 11, 13}}]

(* §5 smoothness: X^(2m)+aX+b, (a,b) != 0, has at most one repeated root, of multiplicity 2 *)
(* a triple root needs f = f' = f'' = 0; f'' = 0 forces x = 0, then f' = 0 forces a = 0 and
   f = 0 forces b = 0. And for a != 0 the common roots of f, f' are the single point below. *)
(* expected: {a == 0 && b == 0, ...} *)
Table[Reduce[Exists[x, (x^(2 m) + a x + b) == 0 && (2 m x^(2 m - 1) + a) == 0 &&
  (2 m (2 m - 1) x^(2 m - 2)) == 0], {a, b}, Complexes], {m, 2, 4}]
(* expected: True (remainder of f mod f' is linear with the single root -2mb/(a(2m-1))) *)
Table[Simplify[PolynomialRemainder[x^(2 m) + a x + b, 2 m x^(2 m - 1) + a, x] ==
  (a (2 m - 1)/(2 m)) (x + 2 m b/(a (2 m - 1)))], {m, 2, 4}]

(* §5 final step: root bookkeeping. Selected real label gets the 2 real roots; the other
   rA - 1 + (m - e) real labels get one conjugate pair each; each of the (e - rA)/2 pairs of
   nonreal labels gets two conjugate blocks. Total conjugate pairs used must be m - 1. *)
AllTrue[Flatten[Table[(rA - 1 + m - e) + 2*((e - rA)/2) == m - 1,
  {m, {3, 5, 7, 11}}, {e, 1, m}, {rA, Select[Range[1, e], EvenQ[e - #] &]}]], TrueQ]
