# Checks for Wall-Humbert-Arrays.md (centered MOG3 through the split Jacobian).
# [1] Choudhry (arXiv 2508.07806) numerical 4x4 arrays: all 16 sums a+b are squares; invariants T2/T1, T3/T1.
# [2] Lemma H (descent form of the slot condition) on random data over Q: for s, T_j rational,
#     s is a slot  <=>  pi'(T) in 2E'(Q)-test (all y+T_j squares)  <=>  pi''(T) test ((y+T_j)/y squares).
# [3] Canonical class of the array variety A_{m,n}: degree mn-2m-2n+2.
from fractions import Fraction as Fr
from math import isqrt
import random

def issq(q):
    q = Fr(q)
    if q < 0: return False
    n, d = q.numerator, q.denominator
    return isqrt(n)**2 == n and isqrt(d)**2 == d

ex = {
 "Thm3 (u1,u2,v1,v2)=(3,1,4,3)": ([44782864, 340218025, 1738222864, 2777290000], [0, 25777136, 1222007600, 1719217136]),
 "Thm4 (m,q,r)=(2,1,3)": ([14400, 266256, 435600, 12110400], [0, 104625, 223744, 12096000]),
}
print("[1] Choudhry 4x4 arrays")
for name, (A, B) in ex.items():
    ok = all(issq(a + b) for a in A for b in B)
    T = B[1:]
    print(f"  {name}: all 16 sums square: {ok}; A all squares: {all(issq(a) for a in A)}; "
          f"T2/T1={Fr(T[1],T[0])}, T3/T1={Fr(T[2],T[0])}")

print("[2] Lemma H equivalences on random rational data")
random.seed(20261230)
bad = 0; slots = 0
for _ in range(20000):
    s = Fr(random.randint(-30, 30), random.randint(1, 6))
    T = [Fr(random.randint(-40, 40), random.randint(1, 4)) for _ in range(3)]
    if s == 0 or any(t == 0 for t in T) or len(set(T)) < 3: continue
    y = s * s
    slot = all(issq(y + t) for t in T)
    a = all(issq(y + t) for t in T)                      # 2-descent on E': v^2 = prod(y+T_j)
    b = all(issq((y + t) / y) for t in T)                # 2-descent on E'': v^2 = y prod(y+T_j), base point (0,0)
    if not (slot == a == b): bad += 1
    slots += slot
print(f"  mismatches: {bad}; slots seen: {slots}")
# planted slots: T_j = w_j^2 - s^2
planted_bad = 0
for _ in range(2000):
    s = Fr(random.randint(1, 50), random.randint(1, 5)); w = [Fr(random.randint(1, 60), random.randint(1, 5)) for _ in range(3)]
    T = [wj * wj - s * s for wj in w]
    if any(t == 0 for t in T): continue
    if not all(issq((s*s + t) / (s*s)) for t in T): planted_bad += 1
print(f"  planted slots failing the E'' test: {planted_bad}")

print("[3] canonical degree of A_{m,n} (complete intersection of (m-1)(n-1) quadrics in P^{mn-1})")
for m, n in [(3,3),(3,4),(3,5),(3,6),(4,3),(4,4),(4,5),(5,5)]:
    print(f"  ({m},{n}): dim {m+n-2}, K = O({m*n-2*m-2*n+2})")
