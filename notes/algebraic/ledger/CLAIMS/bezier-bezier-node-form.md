# Bézier × Bézier node form (2026-12-22)

- **Field / scope:** $P$ (new)
- **Tag:** `[exact]` map + checks, `[numerical]` reach and feasibility (`notes/beyond-octics/scripts/d9_zk_node.py`); relaxation `[proof-review]`
- **Source:** `notes/beyond-octics/D9-session-2.md` §§1–6

Normalise one Bézier to $N:(W^2,W^3-W)$. A monic nonic is the parameter polynomial of $N$ against a second cubic Bézier iff (1) $g(1)=g(-1)$ (group law: $N((W-1)/(W+1))=1$), (2) $g_7=g_8^2/3-3$ (Weierstrass member in the pencil), (3) that member is singular at some $q$. For fixed $q$ these are affine-linear in $g_0..g_7$: the family is a polynomial image of $\mathbb A^6$. In $W$: quadric $3p_2-p_1^2=18$, octic $1+e_2+e_4+e_6+e_8=0$, node condition involving $e_6,e_7,e_9$. Real reach: every $r\in\{1,3,5,7,9\}$. Without (3), a $P$-line in the quadric plus the octic would close D9 (real-feasible in every signature)

<!-- migrated from CLAIMS.md line 232 -->
