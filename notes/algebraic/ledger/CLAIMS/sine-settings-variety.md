# Sine settings variety · canonical class and bigness

- **Field / scope** Geometry over $\mathbb C$ of $W_N(p,q)$: five-term equations $az^{2p}+cz^{p+q}+ez^p+dz^{p-q}+b$ with $N$ ordered marked roots, $\gcd(p,q)=1$. Bears on one final primitive Engine S crossing (Lemma 2.1).
- **Tags** [proof-review]. [exact] Riemann–Hurwitz check for all coprime $p\le12$, $N\le2p$ and block check for $p\le100$ ([script](../../scripts/WALL_sine_settings_rh.py)). [numerical] tangent cone on the binomial-square curve ([script](../../scripts/WALL_sine_settings_binomial.py)).
- **Source** [Sine Settings Variety §§3–5](../../Wall-Sine-Settings-Variety.md).

The normalization has
$K=(N-5)H+(2p-N-1)\sum E_i-\sum_{|I|=c\ge2}\frac{(c-1)(2k-c-2)}2(D^0_I+D^\infty_I)$,
$k=p-q$. For $p\ge4$ the canonical class of $\tilde W_5$ is big.
For $N\le4$, $W_N$ is rational. For $N\ge5$, $\kappa(W_N)\ge\kappa(W_5)$.
Along the binomial-square curve $\tilde W_5$ is canonical:
transversally a cone over a smooth del Pezzo quartic.

**Superseded 2027-01-02.** (Can5) fails at the all-zero
configuration for every $p\ge4$. The fourfold is ruled by
scaling. Bigness here refers to the singular model. The
block formula in §4.2 misses some quotient ramification.
See [correction](retractions/2027-01-02-sine-settings-canonical.md)
and [audit §§2,7](../../Audit-Sine-Settings.md) [proof-review].
