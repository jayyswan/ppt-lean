# pptlib: shared helpers for `notes/algebraic/scripts`

Small, tested routines that were previously copied into many scripts. Use them in new scripts
instead of writing another copy. Run the tests with `python3 -m pytest pptlib` from the
scripts folder (needs python-flint, sympy, numpy).

## Importing

`py -I` / `python3 -I` drops the script's own folder from `sys.path`, so a script imports
`pptlib` (or a sibling script) after this line:

```python
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pptlib import linalg, galois, perms, numeric
```

Read and write data files relative to the script (`os.path.join(HERE, name)`), not the
current directory.

## Modules

| Module | Contents |
|---|---|
| `linalg` | `rank_mod`, `kernel_mod`, `rref_mod` over F_p; `rank_q`, `kernel_q`, `rref_q` over Q (Fractions); `clear_denominators`; `gf2_rank`, `gf2_insert` on integer bitmasks. Pure Python, for small matrices; use flint's `nmod_mat` / `fmpq_mat` for large ones (`kernel_mod` returns the same basis as `nmod_mat.nullspace()`). |
| `galois` | `primes_upto(n)` (n included); `poly_mod`; `inverse_mod_poly`; `squarefree_degrees`; `frobenius_cycle_type(f, p)`; `symmetric_certificate(f, primes)` (an n-cycle, an (n-1)-cycle and a transposition power: all three prove Gal = S_n); `sturm_count`; `rational_reconstruction` (strict: `None` when no fraction within the bound exists). |
| `perms` | Permutations as sequences, `compose(p, q)(i) = p(q(i))`; `inverse`, `cycles`, `cycle_type` (**increasing** order), `order`, `power` (any integer exponent), `closure`, `centralizer_order`, `UnionFind`. |
| `numeric` | `fd_jacobian` (forward differences, complex); `elementary_symmetric`. |
| `outputs` | `guard_outputs(*paths)`: exit before computing if an output file exists, unless `--force` is given. `pop_force()` removes `--force` from `sys.argv` (call it before parsing positional arguments). |

## Not shared, on purpose

- **Path trackers and Newton loops** (`D3P_monodromy`, `D5_monodromy`, `D5_laurent`,
  `N5E_core`, `N5TC_count`, ...). Their step sizes and acceptance rules differ, and changing
  them can change solution counts. Reuse a tracker by importing it from its script.
- **`F1_core.galois_certificate`**: a different certificate (it also proves A_n). Use it from
  `F1_core`.

## Scripts that refuse to overwrite saved results without `--force`

`D3P_monodromy` (fresh runs; `resume` is allowed), `N5E_count`, `N5E_chart`, `N5E_finish`,
`N5E_monodromy2`, `N5E_rebase`, `N5TC_count`, `F1_bring_run`. Their outputs are committed and
come from long or randomised runs.
