# 2027-01-02 · Front 5 · PR 42 review and inverse pairs

[Audit of PR 42](../../Audit-Sine-Settings.md) [proof-review].
For the positive result check §5.1 first. A monic factor
would have an integral root and $C_{n-1}(x)$ divisible
by $A$ at **every** place over its prime. Then check the
simple infinity at $l$, the doubled root upstairs in
characteristic two, and the multiplicity bound in (9).
Check §5.3 separately for disjointness. The recovery in
(10)–(11) uses only the first two sums and the full
coefficient test. Only exactness of the lift degree needs
the disk argument of §4. [Replay](../../scripts/WALL_audit_sine_settings.py).

Independently check the form (1) at the all-zero configuration,
the omitted block inertia of §7, and the passage to $D'$ in
§3.3, where the gonality pencil need not descend. The
two-coordinate uniqueness application in §4.2 depends on
[Sine Generators](../../Wall-Sine-Generators.md), whose
[audit](2027-01-01-sine-generators-audit.md) is still needed.

**Decision.** The question of reaching *some* squarefree
targets by a single crossing is answered in every degree.
The goal still requires a prescribed field. Further work
should distinguish primitives from a readout through pairs.
An unbounded-degree family alone cannot supply all the
inputs required by [Squarefree Trinomials](../../Wall-Squarefree-Trinomials.md).

**Follow-up completed in scope.** [Paired Readouts](../../Wall-Paired-Readouts.md)
excludes a universal full quadratic readout even after a free
choice of generator of the rational field. See [new review](2027-01-02-paired-readouts-audit.md).

**Partial check 2027-01-02 (Claude).** §2 scaling argument audited; §5 theorem confirmed on 407 cases and (6) stress-tested. §2.1 pole order, §3 and §7 still need review. [Log](../LOG/2027-01-02-codex-sine-push-check.md).
