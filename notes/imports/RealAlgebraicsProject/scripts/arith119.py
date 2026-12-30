# arith119.py (audit 119): independent re-derivation of the S95.4 arithmetic.
# V_k in P^{n-1}: CI of degrees 1..k, dim n-1-k, K = O(k(k+1)/2 - n).
from sympy import symbols, solve, Rational
def tri(k): return k*(k+1)//2
print("n | k0=max{k: k(k+1)/2<n} | first non-uniruled level V_{k0+1}: dim, K-degree | T1 needs V_{n-5} reachable? | fact4 V_{n-4}?")
for n in range(4,26):
    k0=max(k for k in range(0,n) if tri(k)<n)
    j=k0+1
    print(f"{n:2d} | k0={k0} | V_{j}: dim {n-1-j}, K=O({tri(j)-n}) | T1 ok={j>=n-5} | fact4 ok={j>=n-4}")
# closed-form thresholds
n=symbols('n')
print("T1:  (n-6)(n-5)/2 < n  roots of n^2-13n+30:", solve(n**2-13*n+30,n), "-> 3<n<10, i.e. n<=9 (n>=6)")
print("f4:  (n-5)(n-4)/2 < n  roots of n^2-11n+20:", solve(n**2-11*n+20,n), "-> n<=8")
# n=10 CY level details
N=9; degs=[1,2,3,4]; m=N-len(degs)
print(f"n=10, V_4: dim {m}, K=O({sum(degs)-N-1}); expected dim of rational-curve families (mod Aut P^1) = -K.C + dim - 3 = {m-3}")
print(f"  expected dim Fano scheme of lines = 2(N-1) - sum(d+1) = {2*(N-1)-sum(d+1 for d in degs)}")
for (nn,k) in [(9,3),(10,3),(8,3),(7,3)]:
    print(f"  lines through a general point of V_{k} (n={nn}): expected dim (n-2) - k(k+1)/2 = {nn-2-tri(k)}")
