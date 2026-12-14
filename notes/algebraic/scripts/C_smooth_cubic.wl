(* Lead C: smooth cubic d y^2 = x^3 + x^2 + eps versus drawable genus-1 curves (ellipse offsets).
   Backend: Wolfram Language. Run each block in the wolfram MCP evaluator or wolframscript.
   Conventions as in D3.md section 7: for a binary quartic the invariants I, J are below, and
   the Jacobian of w^2 = quartic is Y^2 = X^3 - 27 I X - 27 J. *)

IJ[f_, k_] := Module[{c = PadRight[CoefficientList[f, k], 5], a, b, cc, d, e},
  {e, d, cc, b, a} = c;
  {12 a e - 3 b d + cc^2, 72 a cc e + 9 b cc d - 27 a d^2 - 27 e b^2 - 2 cc^3}];

(* 1. Ellipse (A cos th, B sin th). Speed^2 = A^2 sin^2 + B^2 cos^2; with t = tan(th/2) the offset
      curve (any d) is the double cover w^2 = q(t). Normalise B = 1, A = a. *)
q = 1 + 4 a^2 t^2 - 2 t^2 + t^4;
{iO, jO} = IJ[q, t];
Factor[6912 iO^3/(4 iO^3 - jO^2)]   (* 256 (1 - a^2 + a^4)^3 / (a^4 (1 - a^2)^2): Legendre j at a^2 *)
Factor[jO]                          (* -64 (a^2 - 2)(a^2 + 1)(2 a^2 - 1) *)
Table[{aa, Sign[jO /. a -> aa], N[6912 iO^3/(4 iO^3 - jO^2) /. a -> aa]}, {aa, {0.2, 0.5, 0.6, 0.8, 0.95}}]
(* a = 0.6 and a = 0.8 (a^2 = 0.36, 0.64) have equal j = 2198.22 and opposite sign J: both real forms. *)

(* 2. E_eps: y^2 = x^3 + x^2 + eps; depressed x = u - 1/3 gives a4 = -1/3, a6 = 2/27 + eps. *)
jE = Factor[1728 4 (-1/3)^3/(4 (-1/3)^3 + 27 (2/27 + eps)^2)]   (* -256/(eps (4 + 27 eps)) *)
Series[jE, {eps, 0, 0}]                                            (* -64/eps + 432 + ... *)
Factor[Discriminant[x^3 + x^2 + eps, x]]                           (* -eps (4 + 27 eps) *)

(* 3. Codimension of "9 points lie on one cubic Bezier": rank of (control points, s_1..s_9) -> R^18. *)
SeedRandom[7];
vars = Join[Flatten[Array[c, {4, 2}]], Array[s, 9]];
pts = Flatten[Table[Sum[{c[k + 1, 1], c[k + 1, 2]} s[i]^k, {k, 0, 3}], {i, 9}]];
MatrixRank[D[pts, {vars}] /. Thread[vars -> RandomInteger[{-20, 20}, Length[vars]]]]   (* 15: codim 3 *)

(* 4. Codimension of "9 points lie on one affine image of an ellipse offset". *)
SeedRandom[11];
off[th_] := Module[{p = {a Cos[th], b Sin[th]}, v = {-a Sin[th], b Cos[th]}},
  p + d {v[[2]], -v[[1]]}/Sqrt[v . v]];
vars2 = Join[{l11, l12, l21, l22, v1, v2, a, b, d}, Array[th, 9]];
pts2 = Flatten[Table[{{l11, l12}, {l21, l22}} . off[th[i]] + {v1, v2}, {i, 9}]];
val2 = Thread[vars2 -> Join[RandomReal[{-2, 2}, 6, WorkingPrecision -> 40], {3/2, 1, 1/3},
    RandomReal[{0, 6}, 9, WorkingPrecision -> 40]]];
SingularValueList[N[D[pts2, {vars2}] /. val2, 40], Tolerance -> 0]
(* 18 values, exactly one zero (the joint scaling of (a, b, d) against L): rank 17, codim 1. *)
