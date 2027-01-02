# Chebyshev power readout · Descent and recognition

- **Scope** Totally real $S_n$ or $A_n$ input of degree $n\ge9$, $y=C_k(x)$ for a root of $C_n-TC_{n-1}+b$ with settings in a solvable normal extension of $\mathbb Q$.
- **Status** [proof-review], [Real Fibre §§6–8](../../Wall-Real-Fibre.md). [Replay](../../scripts/WALL_real_fibre.py) [exact, interval].

For every positive $k$, $x$ and the settings are real.
Also $x^2,x/T\in\mathbb Q(y)$ and $T^2\in\mathbb Q$.
The [recognizer](../../scripts/RECOGNIZE_real_fibre.py)
factors $f(C_k)$ over the rationals, checks the entire
characteristic polynomial, and gives rational crops
and the ranks of the remaining roots. For $k<n$ two
traces suffice to propose settings. There is a finite
but very large bound if $k$ is unknown. This recognizes
special generators of fields already admitting the
adjacent cosine presentation. It does not produce the
presentation for an arbitrary input.
