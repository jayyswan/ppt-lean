# Humbert class question: finite search (2026-12-16)

Task 4 of `Outreach-and-next-steps.md` §4: for $f = x^5-5x^3+x^2+3x-1$ (totally real $S_5$, disc $24217$),
$K=\mathbb Q(\theta)$, and a non-trivial class $u$, look for $s$ in small solvable fields $F$ with
$u(s-\theta)\in F^\times (FK)^{\times2}$. An $F$-point of the Humbert curve $C_{K,u}$ with $F$ real and solvable
is an $M$-point (`Class-conditions-kummer.md` §2). Backend: PARI/GP 2.17.3 for all exact checks; numpy only
to sieve candidates by quadratic characters.

**Verdict.** No hit for any target class. The search did turn up two pitfalls in test design and one
construction that always ends in a degree-8 step (§1–§3). Misses at bounded degree are what Faltings
predicts for any genus-5 curve, so they are **not** evidence for an MO question (§4). This corrects the
premise of outreach §4.4. Close the brute-force direction.

## 1. Two trivial-class rational points [exact]

$2-\theta$ and $-9/4-\theta$ lie in $\mathbb Q^\times K^{\times2}$ (`HU_verify.gp`). They are the rational points
$(2,\pm1)$ on $w^2=f$ and $(-9/4,\pm59/32)$ on $-w^2=f$. For example, the quadratic $c$ in the tangent
construction gives $f+c^2=(x+9/4)\,x^2(x-1)^2$ identically. So $P-\infty\in 2J(\mathbb Q)$ for these points, and
a test class $[s_1]+[s_2]$ with $s_2\in\{2,-9/4\}$ is just $[s_1]$, hit by $s=s_1$. My first test class,
$(-1-\theta)(2-\theta)$, was degenerate for this reason. **Any future test must check that each summand is
non-trivial.**

## 2. The tangent construction is a degree-8 step [exact]

Take $P_i=(s_i,w_i)$ on $\varepsilon w^2=f$. A quadratic $c$ through both points with
$f-\varepsilon c^2=(x-s_1)(x-s_2)(x-s)(x-q)^2$ gives $[s]=[s_1]+[s_2]$. Indeed, evaluating at $\theta$ makes
$(s_1-\theta)(s_2-\theta)(s-\theta)$ a square up to a rational factor. The remaining parameter $\lambda$ solves an
octic (`HU_tangent.gp`, output `HU_tangent_out.txt`).

| pair | admissible | $\lambda$-polynomial |
| --- | --- | --- |
| $(-1,2)$ on $w^2=f$ (degenerate, §1) | yes | $S_8$, 4 real roots |
| $(0,1)$ on $-w^2=f$ | no ($C_{K,u}(\mathbb R)=\varnothing$) | $S_8$ or $[S_4^2]2$, **0 real roots** |
| $(-9/4,0)$, $(-9/4,1)$ on $-w^2=f$ | yes | $S_8$ with 4 real roots, or a degenerate rational root (§1) times $S_7$ with 3 real roots |

The real-root count matches admissibility. A non-degenerate case gives points over $S_8$ (or $S_7$)
fields. Those fields lie in $P$, but over $P$ the Humbert exception does not arise anyway (`S85.2`). For
$M$ this is the open degree-8 (or degree-7) case.

## 3. Searches [exact]

**Sum classes over Q** (`HU_survey.py`, output `HU_survey_out.txt`). Each rational $s$ gets a bit vector:
quadratic characters at 160 completely split primes (`HU_splitprimes.txt`), plus its real sign pattern.
The class map is a homomorphism, so $[s_1]+[s_2]$ is an XOR.
- At height $\le150$, 271,884 rational points give **271,882 distinct classes**. Over $\mathbb Q$ the class
  map is almost injective, so a sum class is hit only through a genuine Mordell–Weil relation.
- Among 785 admissible sum classes of base points ($b\le4$, $|a|\le8$), the only non-trivial hits are two
  relations, both checked exactly:
  - $[-2]=[-1]+[3]$. This class is admissible ($3>\theta_5$), and $-2\in(\theta_1,\theta_2)$ hits it.
  - $[-2/11]=[3]+[1/3]$.
- Every other hit involves the trivial point $s=2$.

**Fixed targets** (`HU_search.py`, output `HU_search_out.txt`). Before an exact check, the search uses a
necessary condition: at each split prime the quadratic characters of $u(s-\rho_i)$ must agree.
- The control $u=-1-\theta$ returns exactly $s=-1$ and $s=-9/5$ (both exact).
- Targets, all non-trivial over $\mathbb Q$ and admissible: $[0]+[3]$, $[-3]+[1]$, $[1/2]+[3]$, and the
  conjugate-pair class $\theta^2+1$.

| field | search range | survivors |
| --- | --- | --- |
| $\mathbb Q$ | $s=a/b$, $b\le1500$ | 0 |
| $\mathbb Q(\sqrt d)$, $d\in\{2,3,5,6,7,10,11,13\}$ | both conjugates admissible, denominator $\le150$ | 0 |
| $\mathbb Q(\sqrt[3]m)$, $m\in\{2,3,5,6,7\}$ | one real place, coefficients and denominator $\le14$ | 0 |

## 4. Why misses say little [proof sketch]

- $C_{K,u}$ has genus 5, so over any fixed number field it has finitely many points.
- It has infinitely many points of degree $\le3$ only if it has a degree-$\le3$ map to $\mathbb P^1$ or to an
  elliptic curve over $\mathbb Q$ (Harris–Silverman, Abramovich–Harris). For a Humbert curve, every natural
  source of low-degree points is indexed by the $\theta_i$, so it is defined only over the $S_5$ closure of
  $K$, never over $\mathbb Q$:
  - its $g^1_4$'s (the discriminant quintic of the net is the five lines $\ell_i$);
  - the conic bundles on the del Pezzo quartics through it (singular members of each pencil);
  - its $(\mathbb Z/2)^4$ automorphisms.
- So small-field misses are expected whatever the truth over $M$.

They would only mean something against a positive heuristic, and there is none. The class space
$K^\times/\mathbb Q^\times K^{\times 2}$ is infinite, while points of bounded degree are finite.

One positive remark. A single point of degree 3 (over any cubic field) would settle existence for its
class:
- its real conjugate is already an $L$-point;
- the three conjugates form a rational divisor $E_3$, and $|K-E_3|$ is a $\mathbb Q$-rational $g^1_5$;
- the quintic fibres of that $g^1_5$ then give density over $M$, conditional on the quintic theorem (as in
  `Class-conditions-kummer.md` §3).

## 5. Status

- The question stays where `Class-conditions-kummer.md` §5 left it: is $\Theta\cap(c+2J(M))\ne\varnothing$ for
  non-trivial $[u]$?
- What this search adds:
  - the trivial-point pitfall;
  - the fact that the natural construction is an $S_8$ octic with real roots exactly when the class is
    admissible;
  - the fact that bounded-degree searching cannot separate the two answers.
- An MO question on this should be posed directly as the (MS-C)-type statement, not backed by search data.

## Artifacts

`scripts/HU_tangent.gp` (+`_out.txt`), `scripts/HU_survey.py` (+`_out.txt`), `scripts/HU_search.py`
(+`_out.txt`), `scripts/HU_splitprimes.gp` (+`.txt`), `scripts/HU_verify.gp` (+`_out.txt`).
