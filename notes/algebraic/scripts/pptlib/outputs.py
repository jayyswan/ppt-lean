"""Protect saved results.  Many are committed as evidence and took long runs to produce."""
import os
import sys

_force = False


def pop_force():
    """Remove --force from sys.argv and return whether it was given (remembered across calls).

    Call it before parsing positional arguments if --force may come first.
    """
    global _force
    while "--force" in sys.argv:
        sys.argv.remove("--force")
        _force = True
    return _force


def guard_outputs(*paths):
    """Stop now, before any computing, if one of the output files exists and --force was not given."""
    existing = [str(p) for p in paths if os.path.exists(p)]
    if existing and not pop_force():
        sys.exit("refusing to overwrite (pass --force to allow it):\n  " + "\n  ".join(existing))
