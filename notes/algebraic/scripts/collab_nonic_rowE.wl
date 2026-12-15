(* Verification of the collaborator notes of 2026-12-14 (Nonic-Generators.pdf,
   Nonic-Local-Theorem.pdf), see notes/algebraic/Collab-nonic-rowE.md.
   Backend: Wolfram. Every check below returned True / 0 on 2026-12-15. *)

H[u_, v_, w_, z_] := u^10 - 15 u^7 v - 175 u v^3 + 63 u^5 w + 315 u^2 v w - 189 w^2 - 225 u^3 z + 225 v z;

(* ---- 1. The eleven Row E certificates (Generators pp. 2-3) ---- *)
fs = {{-1,5,3,-20,-2,24,0,-9,0},{1,4,-4,-17,5,22,-2,-9,0},{1,7,-1,-25,-2,26,4,-9,-1},
  {1,13,8,-34,-18,28,11,-9,-2},{1,7,6,-19,-17,18,11,-7,-2},{-1,5,10,-20,-15,21,7,-8,-1},
  {1,-5,-2,34,-24,-26,29,-3,-4},{1,4,-3,-19,4,23,-1,-9,0},{-1,0,10,-1,-22,4,15,-4,-3},
  {-1,-2,16,-1,-30,7,17,-5,-3},{-1,1,8,-8,-17,15,12,-8,-2}};
gs = {{-4,22,24,-52,-39,25,17,-3,-2},{4,-4,-17,5,22,-2,-9,0,1},{0,14,12,-24,-23,6,9,0,-1},
  {5,98,2,-266,36,196,-44,-42,12},{9,28,-32,-76,42,52,-22,-10,4},{-4,-4,21,5,-13,-1,2,0,0},
  {38,-70,-304,374,210,-353,56,47,-13},{0,1,0,0,0,0,0,0,0},{10,-25,-50,85,36,-72,4,16,-4},
  {-2,2,10,-2,-11,3,3,-1,0},{29,32,-196,-118,336,128,-158,-26,18}};
sq = {9685993193,11779563529,138041,229,16898785417,1,53,18625670317,18756753353,169457,20370652633};
sig = {{0,1,-3},{9,-2,-4},{1,-2,0},{69,3,-9},{-5,-9,5},{0,0,0},{1,-4,0},{-1,-5,0},
  {-396/13,-885/13,-7},{3,-10,0},{-147,-41,3}};
ee = {{-13,22,-10},{0,1,-2},{-44,39,-11},{-45,59,-15},{-81,99,-19},{-16606,1900,-76},
  {-9,16,-8},{-4,3,-4},{14643669/2197,742197/169,-1780/13},{3,9,-6},{-1125,-21,-7}};
rr = {{1,0},{-1,0},{1,0},{-512,0},{-512,0},{13357,27075},{1,0},{-3,-16},
  {9559548355/28561,25296456771/28561},{-8,49},{-165376,-46080}};
sqfree[n_] := Times @@ (#[[1]]^Mod[#[[2]], 2] & /@ FactorInteger[n]);
rows = Table[Module[{f, g, chi, form, d},
   f = x^9 + fs[[i]].x^Range[0, 8]; g = gs[[i]].x^Range[0, 8];
   chi = Expand[Resultant[f, t - g, x]];            (* charpoly of beta = g(alpha) *)
   form = Expand[(t^3 + sig[[i]].t^Range[0, 2]) ((t^2)^3 + ee[[i]].(t^2)^Range[0, 2])
       + rr[[i, 1]] + rr[[i, 2]] t];
   d = Discriminant[f, x];
   {i, IrreduciblePolynomialQ[f], CountRoots[f, x] == 9, d <= 14^9, sqfree[d] == sq[[i]],
    Expand[chi - form] === 0, IrreduciblePolynomialQ[chi]}], {i, 1, 11}];
(* expected: every entry True *)

(* Worked example, row 01: chi(t) sigma(-t) = P(t^2) - Y(t) *)
chi01 = (t^3 - 3 t^2 + t) ((t^2)^3 - 10 (t^2)^2 + 22 t^2 - 13) + 1;
prod = Expand[chi01 (-t^3 - 3 t^2 - t)];
P01 = Sum[Coefficient[prod, t, 2 k] u^k, {k, 0, 6}];   (* -u^6+17u^5-93u^4+177u^3-113u^2+10u *)
Y01 = -(prod - (P01 /. u -> t^2)) // Expand;            (* t^3 + t *)

(* ---- 2. Identities in the local theorem ---- *)
locals = {
  (* p.2: H nonzero at nine ones and at eight ones + one -1 *)
  H[9, 9, 9, 9] != 0 && H[7, 7, 7, 7] != 0,
  (* p.3: total-degree-3 block at 1, block of size m at s: linear term 37800 m s *)
  Expand[Normal[Series[H[3 + m s, 3 + m s^3, 3 + m s^5, 3 + m s^7], {s, 0, 1}]] - 37800 m s] === 0,
  (* p.3: cubic subfield, d/ds H(y+s) at 0 = -1400 p3^3 *)
  Module[{p, pt},
    p[k_] := Which[k == 0, 9, k == 1, 0, k == 2, p2, k == 3, p3, k == 4, p2^2/6, k == 5, 5 p2 p3/18,
      k == 6, p2^3/36 + p3^2/9, k == 7, 7 p2^2 p3/108];
    pt[k_] := Sum[Binomial[k, j] p[j] s^(k - j), {j, 0, k}];
    Expand[Normal[Series[H[pt[1], pt[3], pt[5], pt[7]], {s, 0, 1}]] + 1400 p3^3 s] === 0],
  (* p.3: 5+4 at p = 2 *)
  Expand[H[5 + 4 q, 5 + 4 q^3, 5 + 4 q^5, 5 + 4 q^7] -
     4725*32 (q + 1)^6 (2 q^4 + 28 q^3 + 102 q^2 + 133 q + 32)] === 0,
  (* p.3: block of size m = 2, 4 with +-a, shifted by q e^3; e^-6 H = 1575 m a^6 (n - n^3) q *)
  And @@ Table[Module[{blk},
      blk[k_] := (m/2) ((a + q e^3)^k + (-a + q e^3)^k) + (9 - m) e^k;
      Expand[Normal[Series[H[blk[1], blk[3], blk[5], blk[7]], {e, 0, 6}]] -
         1575 m a^6 ((9 - m) - (9 - m)^3) q e^6] === 0], {m, {2, 4}}],
  (* p.4: D x k with balanced y; e^-4 H = -1575 a^6 (P1^4 - 4 P1 P3 + 3 P2^2) *)
  Module[{y = {a, a, a, a, -a, -a, -a, -a}, vv = Array[V, 8], pk, ser},
    pk[k_] := Total[(y + e vv)^k];
    ser = Expand[Normal[Series[H[pk[1], pk[3], pk[5], pk[7]], {e, 0, 4}]]];
    Expand[ser + 1575 a^6 (Total[vv]^4 - 4 Total[vv] Total[vv^3] + 3 (Total[y vv^2]/a)^2) e^4] === 0],
  (* p.4: (e x, 1), lowest term 105 S e^6 *)
  Expand[Normal[Series[H[1 + e s1, 1 + e^3 s3, 1 + e^5 s5, 1 + e^7 s7], {e, 0, 6}]] -
     105 (s1^6 - 5 s1^3 s3 + 9 s1 s5 - 5 s3^2) e^6] === 0
};
(* expected: all True *)

(* ---- 3. B5 points are smooth Row E zeros with c1 = c2 = 0 ----
   Codex voight-nonics.md B5 witness for the first Voight field. *)
b5 = Module[{f, U, r, p, p1, p3, p5, p7},
   f = x^9 - 9 x^7 + 24 x^5 - 2 x^4 - 20 x^3 + 3 x^2 + 5 x - 1;
   U = {2, -1, -15, -1, 23, 0, -9, 0, 1}.x^Range[0, 8];
   r = t /. NSolve[Resultant[f, t - U, x] == 0, t, WorkingPrecision -> 60];
   p[k_] := Round[Total[r^k]];
   {p1, p3, p5, p7} = p /@ {1, 3, 5, 7};
   {{p1, p3, p5, p7}, (p1^3 - p3)/3, -2 p1^5/15 + p1^2 p3/3 - p5/5, H[p1, p3, p5, p7],
    D[H[A, B, C, DD], {{A, B, C, DD}}] /. {A -> p1, B -> p3, C -> p5, DD -> p7}}];
(* returned {{2,8,32,135}, 0, 0, 0, {-18900,1575,0,0}} *)

{rows, {P01, Y01}, locals, b5}
