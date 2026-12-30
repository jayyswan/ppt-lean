**Title:** Is the field obtained from the real solvable numbers by iterating real roots of $x^n+ax+b$ real closed?

**Tags:** open-problems, field-theory, galois-theory, real-algebraic-geometry, nt.number-theory

---

Let $L = \mathbb{R}\cap\mathbb{Q}^{\mathrm{solv}}$ be the field of real algebraic numbers whose Galois closure over $\mathbb{Q}$ has solvable Galois group. Let $M$ be the smallest subfield of $\mathbb{R}$ such that

- $L \subseteq M$, and
- if $a, b \in M$, $n \ge 2$, and $\tau \in \mathbb{R}$ satisfies $\tau^n + a\tau + b = 0$, then $\tau \in M$.

So $M$ consists of the real numbers reachable from $L$ by field operations and by repeatedly adjoining *real* roots of trinomials $x^n + ax + b$ whose coefficients were already reached.

**Question.** Is $M$ the field $\mathbb{R}\cap\overline{\mathbb{Q}}$ of all real algebraic numbers?

**What I can show.**

1. *Reduction to odd degree.* $M$ is Euclidean: if $m > 0$ is in $M$, then $\sqrt m$ is a root of $x^2 - m$. So $M$ has a unique ordering, and by Artin–Schreier the question is equivalent to: *every odd-degree polynomial over $M$ has a root in $M$.*

2. *One step is not enough.* A real trinomial $x^n + ax + b$ has at most 3 real roots, since its derivative has at most 2. Let $f$ be a totally real quintic over $\mathbb{Q}$ with Galois group $S_5$ and root $y$. The largest solvable subextension of its splitting field is $\mathbb{Q}(\sqrt{\operatorname{disc} f})$, so $f$ stays irreducible over $L$, and $L(y)$ has five real embeddings over $L$. A generator $\tau$ of $L(y)$ would then have five real conjugates over $L$, so $\tau$ is not a root of any trinomial over $L$. In other words, $L(y) \neq L(\tau)$ for every real trinomial root $\tau$ over $L$, which is why the question is about towers.

3. *Degree 5 with one real root.* Classical Bring–Jerrard works over $L$ in this case. On the trace-zero part of $K \otimes L$ (with $K = \mathbb{Q}(y)$), the trace form has signature $(2, 2)$. Since $L$ is Euclidean, the quadric $\operatorname{Tr}(\tau^2) = 0$ contains an $L$-rational line. The binary cubic $\operatorname{Tr}(\tau^3)$ restricted to that line has a real root, which lies in $L$. This gives (generically) a generator with characteristic polynomial $x^5 + c_4x + c_5$, so $y \in M$. The same argument removes three coefficients in any degree $D$ whenever the field has at least 2 complex places, but I don't see how to continue.

4. *Relation to the complex version.* If the answer is yes, then $M(i) = \overline{\mathbb{Q}}$. Then $\overline{\mathbb Q}$ is also obtained from $\mathbb{Q}$ by iterating (complex) roots of trinomials, since cubics and radicals reach $\mathbb{Q}^{\mathrm{solv}}$. So this question is a real-roots-only strengthening of the tower form of [Expressing every algebraic number using roots of trinomials?](https://mathoverflow.net/questions/214693), which asks the one-step version over $\mathbb{Q}$ with complex roots allowed.

**What I'd like to know.**

- Is this known, or does it follow from known results? I couldn't find the complex tower version settled either. It seems to sit near Hilbert's 13th problem and resolvent degree, but resolvent degree concerns generic polynomials, and I don't see how its upper or lower bounds apply to individual algebraic numbers.
- The first cases I can't settle: is a real root of an $S_5$ quintic with 3 or 5 real roots in $M$?
- A weaker variant would also interest me: allow $M$ to be closed under real roots of all polynomials of degree $\le d$ over $M$ for some fixed $d$, in addition to trinomials.

*Motivation:* this came up in studying which real numbers a family of geometric constructions can reach. The constructions intersect curves, so they can only produce real points. They are known to reach $L$ and to be closed under real roots of $x^n + ax + b$ and of polynomials of degree $\le 8$, so a yes answer (even for the $d = 8$ variant) would show they reach every real algebraic number.
