# Offset-sine horizontal readout: where it sits

2027-01-01 · Claude Code (Opus 5.5) · Front 5 / sine line · full $P$

- **Source:** Arya's question (thread "Find next step after Codex sine work"): curves from the sine under offsets and affine maps.
- **Readout [proof-review, by hand].** Cross a nested offset/affine image of $y=\sin x$ with a line in the image of the $x$-direction. Then walk back to $(t,\sin t)$ by circles of the offset radii through the intermediate curves, and invert the affine maps. This reads $s=\sin t$ with $s+R(u)=c$, $u=\cos t$, $s^2+u^2=1$, where $R$ is built from the offset radicals $\sqrt{Q_j(u)}$.
- **Prior coverage.** [Sheared-sine §3](../../../warp/sheared-sine-intersections.md) covers single offsets (transcendental targets). [Cusp Engines §2](../../Wall-Cusp-Engines.md) Theorem T covers one offset layer over a sine base: it adds only the indefinite radicand $1-u^2$, and no new arithmetic beyond Reciprocal Sections' simultaneous squares.
- **What to check.** Affine maps *between* offsets make the radicals nested, $\sqrt{Q(u,\sqrt{Q_1(u)})}$. Theorem T is per step over its data field, so such a word is a tower, and the relevant comparison is parabola affine-offset words ([Sextic interactions](../../../beyond-octics/Sextic-interactions.md), Front 5 §1.5). Open: does the circle base relation ($u=2m/(1+m^2)$, $s=(1-m^2)/(1+m^2)$) give a nested-word family that parabola words ($s=u^2$) don't? Expect no, because both bases are rational in $m$, but this has not been checked.
