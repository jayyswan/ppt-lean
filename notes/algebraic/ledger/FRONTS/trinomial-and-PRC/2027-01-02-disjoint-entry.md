# 2027-01-02 · First entry in an arbitrary algebraic tower

[Disjoint Entry](../../../Wall-Disjoint-Entry.md) [proof-review]
settles (DE) for $n\ge9$. At the first step bringing the
prescribed splitting field into the normal closure, the
factor over the previous normal closure with the discriminant
square root has degree at least $2^{n-2}$ for even $n$,
$2^{n-1}$ for odd $n$, if disjoint. These minima are attained.
Without disjointness a root-free entry costs at least
$\binom n2$, also sharp. For $n\ge128$ and degree below
$\binom n{11}$ a totally real input yields a factor of
degree at most ten over the actual step. Full $P$ obtains
a root by [AllDecics](../../../../../Pptc/Algebraic/Decic/AllDecics.lean#L39)
[Lean] if the step is available there. The missing part
is to produce an entry by an available operation.
[Claim and checks](../../CLAIMS/disjoint-entry-degrees.md).
