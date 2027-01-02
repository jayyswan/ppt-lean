# Disjoint entry · Degree at which a first entry must contain a root

- **Field / scope** Input with group $S_n$ or $A_n$, $n\ge9$, over a characteristic-zero field; first step of any finite algebraic tower whose normal closure contains the splitting field. Group theory only: says nothing about which entries an engine can draw.
- **Tag** [proof-review]. Spot-checked 2027-01-02 (Claude): GAP maximal-subgroup indices of $S_9,S_{10}$ and $\mathbb F_2$ composition factors of $A_{10},A_{11}$ agree with §§4–5.
- **Source** [Disjoint Entry §§2–6](../../Wall-Disjoint-Entry.md).

A first entry of degree $m<\binom n2$ already contains an input
root, with $n\mid m$. The bound is sharp: $s_1+s_2$ is root-free of
degree $\binom n2$. An entry disjoint from the input's splitting
field needs degree at least $2^{n-2}$ ($n$ even) or $2^{n-1}$
($n$ odd), also sharp. For $n\ge128$ and degree below
$\binom n{11}$, a totally real entry yields a root by a
degree-at-most-ten operation. Here the input must be totally
real and the step must be available in $P$. The degree $m$
counts the factor over the preceding normal closure with
the discriminant square root. [Additional checks](../../scripts/WALL_disjoint_height_checks.py)
[exact] test signs, block examples and index bounds.
