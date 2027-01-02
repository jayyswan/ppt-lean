# Golden slice · Trace form and settings-curve dichotomy

- **Field / scope** Full $P$. Slice $H=C_n+aC_{n-1}+b$ of Engine S, settings in a field $B\subset P$, target $K$ of degree $n\ge5$ with group $S_n$ or $A_n$.
- **Tags** [proof-review]; identities [numerical] [check](../../scripts/CHECK_chebyshev_slice_traces.py).
- **Source** [Golden Slice Global §§2–3](../../Wall-Golden-Slice-Global.md).

The charpoly of a generator $x$ of $E/B$ is $C_n+aC_{n-1}+b$ iff
$\operatorname{Tr}C_k(x)=(\operatorname{Tr}x)^k$ for $2\le k\le n-1$. Settings reaching $K$
are the $B$-points of a twisted surface $V_K$. Any non-constant curve of settings
reaching $K$ is isotrivial ($M=1$) or has geometric monodromy $M\supseteq A_n$. In the
second case Special Curves Theorem G bounds its gonality from below. Only engine-dominated
curves remain, which is the Way Around §4 positive test. Wall unchanged.

**Update 2027-01-02.** Engine-curve case reformulated as (NF): a norm-form factor from $K$ in a crossing polynomial over the base curve. Bounded-gonality bases are excluded for $n>449344$ (via Codex's bound). Open break point (NF$_2$) over the Galois closure curve of one crossing. The degree-5 slice surface has no lines [exact]. See [§8](../../Wall-Golden-Slice-Global.md).
