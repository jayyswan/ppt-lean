# 2027-01-01 · Rational Kernels

**2027-01-01 UTC · Front 4 · [Rational Kernels](../../Wall-Rational-Kernels.md) [proposal].**
Each scaled offset has squared length $1+b(b-1)/(t^2+b)$.
Can a crossing with a second, independent slope add one signed fraction
at a time while retaining a real branch and a readable first slope?
§2 [proof-review] checks why a single circle retains mixed terms.
No construction of the signed sum is known here.

<!-- migrated from IDEAS.md line 11 -->

*~~Paused~~ 2027-01-01 (Claude review, [Rational Kernels Review](../../Wall-Rational-Kernels-Review.md)):*
§1 is correct but restates the wall. §2 holds only as a functional identity and is covered by
Square Sections §2. The two-slope crossing of §3 reduces to finding a $P$-point
on a partner variety (the Double Offsets §5 partner problem with target $F(t^2)$). The
partial-fraction shape drops out at that step. Conics and single-chain readouts
are excluded on the orbit under (H). Two-term partners exist over $\mathbb R$ for $n=2$ [numerical].
Reopen only with structure on that variety, for example a rational family of partners for unbounded $n$.

*Active again 2027-01-01, at the user's direction ([Partners](../../Wall-Rational-Kernels-Partners.md)).*
Sharpest open step: find one $s\in L_*=P(t_*,\rho_i)$, $s\ne\pm t_*$, with about $n2^{n-2}$
shifts $\beta\in P$ such that $s^2+\beta$ is a square in $L_*$. These are $P$-points on a
conjugate-branched square curve of genus $\ge769$. The weights then follow by linear algebra.
First try: $s=t_*u(X_*)$, which gives square identities in the input algebra with the classes
$\langle X,X+b_i\rangle$ allowed. Also: exact Gröbner for the $n=2$ fibre of (4).

*Update 2027-01-01 (exact $n=2$, [Partners §6](../../Wall-Rational-Kernels-Partners.md)):* $Q=0$ is exactly the trivial
reparametrisation component, and $P=0$ has no $K$-points [exact, Singular over Q]. Every nontrivial
$n=2$ partner has $d=4$, so each shift is a point on a genus-5 curve. The spare parameters cannot lower
this genus [proof-review]. Sharpest open step: for $n\ge3$, decide whether partners with $s^2\in A$
(minimal genus $1+(n-3)2^{n-2}$) exist. Then find points on the fixed-genus shift curves. The Gröbner
degree of the $n=2$ main component is unfinished (parametrise $C_s$ first).

*Update 2027-01-01 ([Partners §7](../../Wall-Rational-Kernels-Partners.md)):* the §6 emptiness came from using only
$m=2$ terms. A 10-term partner with rational settings works for $n=2$, and $n=3$ works through positive-rank elliptic
shift curves. Its *cheapest family* coincides with the Reciprocal Sections simultaneous-squares route. Novelty is qualified: the generator and adaptive-shift freedoms were studied in Elliptic Shifts, Helper After Field and Count Before Searching.
**Sharpest open step:** a generator $\theta=Xc^2$ of the input algebra and a shift $b$ with $n+1$
$P$-points on $\{\beta:(\theta+b)(\theta+\beta)\in A^2\}$ (genus $\ge5$ for $n\ge4$). This is the current
assignment's square-identity problem, with the generator free.

*Update 2027-01-01, after the user's review ([Partners §8](../../Wall-Rational-Kernels-Partners.md)). Kept separate, not merged into the main assignment.*
Arya's $n=4$ projective construction checked [exact]: settings lie in $\mathbb Q(\sqrt{f(q)})$, so a degree-4 test would say nothing.
[proof-review] Within the offset class (narrowed below to symmetric offset sums at smooth crossings) square witnesses are forced term by term, but in the
*crossing field*, where $Z$'s classes come free. The only geometric escape left is arc length, which is open beyond the one-step
Huber–Wüstholz scope (corrected below; the earlier wording "governed by Toolkit Escape `[conditional]`" was wrong). The degree-5 slice gives a new $S_5$ quintic [exact, one instance].
**Sharpest open step:** exploit the free $Z$-classes of the crossing field (twists by $\prod_S(X+b_i)$, projective multipliers)
in a way the input-field formulation cannot, or find a primitive outside Thm 7 that accumulates without witnesses.
A failed search would deprioritise this direction, not rule it out.

*Update 2027-01-01, after Arya's review of §8 ([Partners §8.2, §9](../../Wall-Rational-Kernels-Partners.md)).*
Corrections: Proposition 3 narrowed to symmetric offset sums at smooth crossings (Arya's $y=x^4$ counterexample; [retraction](../CLAIMS/retractions/2027-01-01-rational-kernels-witness-forcing-scope.md)).
The arc-length line of the previous update was wrong: Toolkit Escape Thm A rests on *published* Huber–Wüstholz theorems (one step);
only the chain obstruction (C) is conditional (André, Schanuel). Arc-length accumulation over chains is **open**, not governed by a no-go.
[proof-review] Arya's ellipse decomposition holds for every crossing with $s_*^2\in K(X_*)$ and independent classes (non-constant $c$ included):
one sub-chain against one ellipse, checked numerically for $n=2,3$ and non-constant $c$. So the multi-term two-slope advantage disappears in that range.
**Sharpest open step:** crossings with $s_*^2\notin K(X_*)$ (Prop 9.3, the §6 main component), where no split is known. Find one whose class
components are not fixed-curve crossings, or extend the decomposition via the Galois orbit of $s_*$. Also open: arc-length accumulation.

*Update 2027-01-01 ([Partners §10](../../Wall-Rational-Kernels-Partners.md), at Arya's request).* [proof-review] Crossings with $s_*^2\notin K(X_*)$
split over $K_1=K(X_*,s_*^2)$ ([claim](../CLAIMS/rational-kernels-twisted-decomposition.md)). A component pairs a $W$-group with the $Z$-terms that
$K_1$ merges, i.e. those with $\sqrt{(X_*+b_i)(X_*+b_k)}\in K_1$. Per-term witnesses are needed in $K_1$. The $n=2$ main component is the genuine
two-term case, checked at 2500 digits. Its $\beta=(5,7)$ settings have no algebraic relation of degree $\le48$. So within symmetric smooth crossings
nothing accumulates across classes that are independent over $K_1$.
**Sharpest open step for the front:** the cases outside that scope: singular crossings (branch fields differ), non-symmetric placements
($K_1$ may contain $t$-classes), and arc length over chains. Also open: a main-component partner with settings in a known subfield of $P$
(it needs 6 points on one genus-5 curve for fixed $s$).

*Update 2027-01-01 ([Partners §11](../../Wall-Rational-Kernels-Partners.md), at Arya's request).* [proof-review] Any placement and nested offsets: at smooth
crossings every radical is forced into $L_*$, radical by radical ([claim](../CLAIMS/rational-kernels-general-placement-witnesses.md)). Witness-free means
a rational curve through the orbit (the original kernel problem). Singular crossings relax only to the branch field. Conjugate-branch nodes with
$v\in K_0$ give one extra class and axis readouts. An $n=2$ merging partner with settings in $L\subseteq P$ was built from $S_4$ plane sections
([claim](../CLAIMS/rational-kernels-merging-partner-in-p.md)). The method is capped at $d\le5$.
**Sharpest open steps:** nodes with $v\notin K_0\langle t,\rho_i\rangle$; points with $\ge3$ branches; drawable high-degree rational kernels through the
Galois orbit; arc-length chains (Toolkit Escape (C), conditional only).
