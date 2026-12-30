# census94.py (session 94, S94.4): canonical class O(m) (or m(H1+H2)) of the degree-n engine targets as complete
# intersections, and the BDELU first-step bound cov.gon >= m + 2 (valid if the singularities are canonical, unchecked).
#   V_k = {p1..pk = 0} in P^{n-1}: K = O(k(k+1)/2 - n); fact 4 (x^n = cubic): k = n-4; T1 (x^n = quartic): k = n-5.
#   M_{n,K} (fact 7): {Tr y^k = pi_k, k <= n-2} closed in P^n: K = O((n-2)(n-1)/2 - n - 1).
#   Engine S (p,1), n = 2p (even) or n = 2p-1 (root at theta = pi, one more linear condition, same K up to the shift):
#     Y = {Tr z^k = Tr z^-k = 0, k <= p-2}/rotation in the A_{2p-1} root-polytope toric variety (-K = H1+H2):
#     K_Y = ((p-2)(p-1)/2 - 1)(H1+H2).  (odd n: computed as p = (n+1)/2 with the extra hyperplane, K unchanged
#     since the hyperplane section is in the same ambient: K_Y' = K_Y + H... see note in sec0bs: listed for even n only.)
def tgt(n):
    out = {}
    out['V_{n-4} (fact 4)'] = (n-4)*(n-3)//2 - n
    out['V_{n-5} (T1)'] = (n-5)*(n-4)//2 - n
    out['M_{n,K} (fact 7)'] = (n-2)*(n-1)//2 - n - 1
    if n % 2 == 0:
        p = n//2; out['Y Engine S (p,1)'] = (p-2)*(p-1)//2 - 1
    return out
print('n | target | m | bound m+2 | >= n ?')
for n in range(9, 17):
    for k, m in tgt(n).items():
        print(n, '|', k, '|', m, '|', m+2, '|', 'yes' if m+2 >= n else 'NO')
