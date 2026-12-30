# chain95.py (session 95): chain-stall arithmetic. V_k in degree n: K = O(k(k+1)/2 - n).
# k0(n) = largest k with V_k Fano (k(k+1)/2 < n); chains by rational curves through general points reach V_{k0+1}.
for n in range(6, 22):
    k0 = max(k for k in range(0, n) if k*(k+1)//2 < n)
    cy = [k for k in range(1, n) if k*(k+1)//2 == n]
    print(f"n={n:2d}  k0={k0}  reach V_{k0+1}  T1 needs V_{n-5}  fact4 needs V_{n-4}  "
          f"T1 ok={k0+1 >= n-5}  fact4 ok={k0+1 >= n-4}  CY level={cy}")
