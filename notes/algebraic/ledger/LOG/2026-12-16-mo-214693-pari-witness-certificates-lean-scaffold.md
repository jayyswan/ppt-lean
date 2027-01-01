# 2026-12-16 - OpenCode (DeepSeek V4.1 Flash Free) - MO-214693: PARI witness certificates + Lean scaffold (Scratch)

- **Front:** `FRONTS/trinomial-and-PRC.md` (MO 214693)
- **Correction:** PARI/GP 2.17.3 IS installed on this machine: `%LOCALAPPDATA%\Pari64\gp.exe` (per-user install; registry key `HKLM\SOFTWARE\WOW6432Node\...\Pari64-2-17-3`; not on PATH, and bare `gp` is PowerShell's alias for `Get-ItemProperty`). The "PARI is not installed" notes in `F1_core.py` are environment-specific and should not be repeated.
- **Outcome `[exact]`** (`notes/algebraic/scripts/mo214693_witness_checks.gp` -> `_out.txt`): `g = X^3+2X-1` irreducible with `nfdisc = -59` and `polgalois = S3`; `f = X^27+2X^9-1` irreducible (deg 27); `fb` irreducible (deg 81, 28 nonzero terms); `x^9 - theta` irreducible over `Q(theta)` (theta is not a cube); `x^3-(1+alpha)` irreducible over `Q(alpha)` with `norm(1+alpha) = 4`; primes above 2 have `(e,f) = (1,1)` and `(1,2)`; `factorpadic(fb,3,10)` is a single factor of degree 81, so `[Q_3(beta):Q_3] = 81`; the Newton polygon of `fb` at 3 is flat (all coefficients 3-adic units).
- **Lean:** new `Pptc/Scratch/Mo214693.lean` (Scratch, so `sorry` is allowed). Proved: monicity of `g`; `Irreducible g` (reduce mod 3 to `X^3+2X-1`, no roots since `x^3 = x` in `ZMod 3`, then Gauss via `Monic.irreducible_of_irreducible_map` and `Monic.irreducible_iff_irreducible_map_fraction_map`); and the prime-degree-3 Capelli wrapper from `X_pow_sub_C_irreducible_of_prime`. Five `sorry`s pin the tower inputs.
- **Wall:** the remaining inputs need (i) the mod-2 residue argument that `theta` is not a cube (requires `O_K = Z[theta]`, i.e. `disc = -59` squarefree) and (ii) the norm computation `N(1+alpha) = 4`. Neither is in Mathlib today.
- **Artifacts:** `notes/algebraic/scripts/mo214693_witness_checks.gp` (+ `_out.txt`), `Pptc/Scratch/Mo214693.lean`.

<!-- migrated from LOG/2026-12.md line 143 -->
