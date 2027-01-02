# 2027-01-02 · Front 5 · Review of paired readouts

[Paired Readouts](../../Wall-Paired-Readouts.md) [proof-review].

1. Check [Audit §4](../../Audit-Sine-Settings.md) on the
   sparse disk first. For Theorem A check the order-five
   operator's Laurent width, descent through the sign
   ambiguity, and the half-integral valuation case in §5.
   For the independent [12-column replay](../../scripts/WALL_paired_readouts.py)
   check the Wronskian and its residues when a zero of $B$
   is an endpoint.
2. For §§6 and 9 audit the [earlier common-zero
   estimate](2027-01-01-sine-generators-audit.md) before
   using the asymptotic statements. Check the eight-point
   intersection in the torus, the coset count for a large
   frequency gcd, and descent by joint weight differences.
3. Check separately §7 on the splitting cover. The perfect
   permutation group on nine blocks should give five
   consistently chosen signs after a cover of degree at most
   32, irrespective of the size of the full sign group.

**Decision.** The bounded-degree full paired readout on a
rational generator is closed in scope. A generator chosen
only over a larger available field can have a long arithmetic
readout back to the target. Neither the small local degree
nor the rational chart descent automatically holds for that
choice. [Paired Auxiliaries](2027-01-02-paired-auxiliaries-audit.md)
now covers arbitrary frequencies for the bounded readout,
and arbitrary recovery for pairs of bounded coefficient
span or sublinear degree in any rational input generator.
The dense case remains open.
