"""Exact linear algebra on lists of rows: over F_p (p prime), over Q, and over F_2 on bitmasks.

Pure Python, for small matrices.  For anything large use flint's nmod_mat / fmpq_mat directly;
kernel_mod returns the same basis as nmod_mat.nullspace().
"""
from fractions import Fraction
from math import lcm


def _rref(A, ncols, inverse, reduce):
    """Row-reduce A in place on its first ncols columns; return the pivot columns."""
    pivots = []
    for c in range(ncols):
        r = len(pivots)
        if r == len(A):
            break
        k = next((i for i in range(r, len(A)) if A[i][c]), None)
        if k is None:
            continue
        A[r], A[k] = A[k], A[r]
        inv = inverse(A[r][c])
        A[r] = row = [reduce(x * inv) for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c]:
                f = A[i][c]
                A[i] = [reduce(x - f * y) for x, y in zip(A[i], row)]
        pivots.append(c)
    return pivots


def _kernel(A, pivots, ncols, reduce):
    """Kernel basis read off a reduced matrix: one vector per free column, with entry 1 there."""
    basis = []
    for free in (c for c in range(ncols) if c not in pivots):
        v = [reduce(0)] * ncols
        v[free] = reduce(1)
        for row, c in zip(A, pivots):
            v[c] = reduce(-row[free])
        basis.append(v)
    return basis


def _width(rows, ncols):
    if ncols is None:
        ncols = len(rows[0]) if rows else 0
    if any(len(r) != ncols for r in rows):
        raise ValueError("rows must all have length %d" % ncols)
    return ncols


def rref_mod(rows, p, ncols=None):
    """(reduced row echelon form mod the prime p, pivot columns)."""
    ncols = _width(rows, ncols)
    A = [[x % p for x in r] for r in rows]
    return A, _rref(A, ncols, lambda x: pow(x, -1, p), lambda x: x % p)


def rank_mod(rows, p):
    return len(rref_mod(rows, p)[1])


def kernel_mod(rows, ncols, p):
    """Basis of {v : rows . v = 0} mod the prime p."""
    A, pivots = rref_mod(rows, p, ncols)
    return _kernel(A, pivots, ncols, lambda x: x % p)


def rref_q(rows, ncols=None):
    """(reduced row echelon form over Q, pivot columns), entries Fraction."""
    ncols = _width(rows, ncols)
    A = [[Fraction(x) for x in r] for r in rows]
    return A, _rref(A, ncols, lambda x: 1 / x, lambda x: x)


def rank_q(rows):
    return len(rref_q(rows)[1])


def kernel_q(rows, ncols):
    """Basis of {v : rows . v = 0} over Q."""
    A, pivots = rref_q(rows, ncols)
    return _kernel(A, pivots, ncols, Fraction)


def clear_denominators(v):
    """The integer vector d*v, d the lcm of the denominators of v."""
    d = lcm(*(x.denominator for x in v))
    return [int(x * d) for x in v]


def gf2_insert(basis, x):
    """Insert the bitmask x into the F_2 basis (a dict); return whether the span grew."""
    while x:
        j = x.bit_length() - 1
        if j not in basis:
            basis[j] = x
            return True
        x ^= basis[j]
    return False


def gf2_rank(rows):
    """Rank over F_2 of rows packed as integer bitmasks."""
    basis = {}
    for x in rows:
        gf2_insert(basis, x)
    return len(basis)
