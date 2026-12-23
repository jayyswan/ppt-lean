#!/usr/bin/env python3
"""AUDIT_wt_identities.py  (Audit-Witness-Traces.md, audit of Wall-Witness-Traces.md)

[exact] symbolic check of the one identity behind Theorem T, for generic roots s_1..s_m (m = 2..6):
    f(X) = prod_i (X - s_i),   (f(X) - f(T))/(X - T) = sum_{k<m} e_k(T) X^k,
    sum_{k<m} s_i^k e_k(s_j) = delta_{ij} f'(s_j).
Equivalently A^T E = D with A_{k,i} = s_i^k, E_{k,j} = e_k(s_j), D = diag f'(s_j); hence E D^{-1} = (A^T)^{-1},
which gives both the trace-dual basis property Tr(s^a delta_k) = [a = k] (delta_k = e_k(s)/f'(s)) and the
recovery y_j = sum_k tau_k e_k(s_j)/f'(s_j) for ANY values y_i with tau_k = sum_i s_i^k y_i.
The e_k are computed from the coefficients of f by the recurrence e_{m-1} = 1, e_{k-1} = T e_k + a_k.
"""
import sympy as sp

for m in range(2, 7):
    s = sp.symbols(f"s1:{m + 1}")
    Xv, T = sp.symbols("X T")
    f = sp.expand(sp.prod([Xv - si for si in s]))
    a = [f.coeff(Xv, j) for j in range(m + 1)]
    e = [None] * m
    e[m - 1] = a[m]
    for k in range(m - 1, 0, -1):
        e[k - 1] = sp.expand(T * e[k] + a[k])
    # sanity: (f(X)-f(T))/(X-T) == sum e_k(T) X^k
    lhs = sp.expand(sp.cancel((f - f.subs(Xv, T)) / (Xv - T)))
    rhs = sp.expand(sum(e[k] * Xv**k for k in range(m)))
    assert sp.expand(lhs - rhs) == 0
    ok = True
    for i in range(m):
        for j in range(m):
            val = sp.expand(sum(s[i]**k * e[k].subs(T, s[j]) for k in range(m)))
            target = sp.expand(sp.prod([s[j] - s[l] for l in range(m) if l != j])) if i == j else 0
            if sp.expand(val - target) != 0:
                ok = False
    print(f"m = {m}: sum_k s_i^k e_k(s_j) = delta_ij f'(s_j) for all i, j: {ok}")
print("done")
