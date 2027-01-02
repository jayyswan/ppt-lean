# 2027-01-01 · Front 5 · Global test for a single sine crossing

Review of commit d0ff38f (Codex sine notes). The sine obstructions
(Sine Generators §6, Sine Ramification, Radical Sine §§5–6, Wild Sine)
are local, so they are void on fields containing $L$ (S98.1) and their
inputs have large local inertia, outside the squarefree-discriminant
target of [INDEX §1](../INDEX/20-where-things-stand.md). Do not extend them.

**Next test.** One final Engine S crossing reads a prescribed root iff the
twist by the input's $S_N$-torsor of $Y_{N,p,q}$, the $N$-fold fibre product
over $\mathbb P^4$ of the cover $\{(S,z):S(z)=0\}$ of five-term equations,
has a point over $P$. $Y$ has dimension 4 for every $N$.
(1) Decide by Riemann–Hurwitz for which $N$, uniformly in $p,q$,
$Y/S_N$ is of general type. (2) Classify its special subvarieties
(imprimitive phase cosets, sparse-factor families, Möbius family) and test
whether any carries a primitive squarefree-discriminant $S_N$ twist.
Either outcome settles the sine route's place on the wall map.
Write-up: project file `analyses/sine-line-next-step-2027-01-01.md`.

**Update (same day).** Step (1) done up to one hypothesis:
[Sine Settings Variety](../../Wall-Sine-Settings-Variety.md) computes the
canonical class and proves it big for $p\ge4$. General type of every
$W_N$, $N\ge5$, follows from (Can5), canonical singularities of the
normalized $W_5$. (Can5) is proved on the binomial-square curve and open
at excess strata. Step (2) is open: start with the excess strata of §5.

**Way around (same day).** [Sine Way Around](../../Wall-Sine-Way-Around.md):
general type excludes covering families only. Unordered settings are
rational (Prop. A). Engine curves (Lemma E) have dense $P$-points and
unbounded gonality, so they escape Special Curves Theorems Q and G.
Open test: a non-isotrivial map from an engine curve into $Y^f$ or $W_K$.
Rational and elliptic curves are expected to be isotrivial or degenerate
(Brownawell–Masser heuristic, §4). Prove that first.
