"""Check the induction base and recover the parameters using an unlabelled
tangent space. See Wall-Reciprocal-Sections.md section 6. SymPy + python-flint.
"""
from itertools import combinations_with_replacement
from flint import nmod_mat, nmod_poly
from WALL_reciprocal_sections import norm_polynomial


def polynomial_matrix_rank(cols, n, p):
    return nmod_mat([[int(v[i]) for i in range(n)] for v in cols], p).rank()


def dependencies(cols, n, p):
    """Columns are residue classes in the power basis."""
    mat = nmod_mat([[int(v[i]) for i in range(n)] for v in cols], p).transpose()
    mat, dim = mat.nullspace()
    return [[int(mat[j,i]) for j in range(len(cols))] for i in range(dim)]


def recover(F, tangent):
    # This function receives only the monic polynomial and the RREF basis
    # for the derivatives of its coefficients. All arithmetic is mod p.
    n, p = F.degree(), F.modulus()
    k = len(tangent)//2
    x = nmod_poly([0,1],p)
    zero = nmod_poly([],p)
    dep = dependencies([(x*v)%F for v in tangent]+tangent,n,p)
    assert len(dep) == k
    D = [sum((c*v for c,v in zip(row,tangent)),zero) for row in dep]
    assert polynomial_matrix_rank(D,n,p) == k
    pairs = list(combinations_with_replacement(range(k),2))
    cols = [(D[i]*D[j]*x**e)%F for i,j in pairs for e in range(4)]
    ker = dependencies(cols,n,p)
    assert len(ker) == k
    matrices = []
    for row in ker:
        mat = [[zero for j in range(k)] for i in range(k)]
        for t,(i,j) in enumerate(pairs):
            val = nmod_poly(row[4*t:4*t+4],p)
            mat[i][j] = mat[j][i] = val*(2 if i == j else 1)
        matrices.append(mat)
    # In this split test we can find all exceptional inputs by evaluating
    # the stacked matrix at the p possible scalars. Its kernel lines are
    # the dual basis up to independent scales.
    roots, lines = [], []
    for t in range(p):
        mat = nmod_mat([[int(v(t)) for v in row]
                        for m in matrices for row in m],p)
        V,dim = mat.nullspace()
        if dim:
            assert dim == 1
            roots.append(t)
            lines.append([int(V[j,0]) for j in range(k)])
    assert len(roots)==k
    dual = nmod_mat(lines,p).inv().transpose()
    d = [sum((int(dual[i,j])*D[j] for j in range(k)),zero) for i in range(k)]
    squares = [((x-t)**3 * y**2)%F for t,y in zip(roots,d)]
    pivot = next(i for i in range(n) if squares[0][i])
    ratios = [int(c[pivot]/squares[0][pivot]) for c in squares]
    assert all(r and r*squares[0]==c for c,r in zip(squares,ratios))
    e = [((x-t)*y)%F for t,y in zip(roots,d)]
    relations = dependencies([squares[0]]+[(e[i]*e[j])%F for i,j in pairs],n,p)
    assert len(relations) == 1
    r = relations[0]
    res = {}
    for i,t in enumerate(roots):
        coefficient = -r[1+pairs.index((i,i))]*pow(r[0],-1,p)
        res[(-t)%p] = coefficient*ratios[i]%p
    return res


def check():
    k, p = 5, 1153
    a = [6**(k+i) for i in range(k)]
    b = [6**(4*i) for i in range(k)]

    def red(diff=None):
        f = norm_polynomial(b,a,1,diff)
        return nmod_poly([int(t)%p for t in reversed(f.all_coeffs())],p)

    F = red()
    n = F.degree()
    assert F.factor()[1] == [(F,1)] and n == 80
    x = nmod_poly([0,1],p)
    one = x**0
    U = red(0)%F
    assert not U.is_zero()
    Ui = U.pow_mod(p**n-2,F)
    y = [(red(i+1)*Ui)%F for i in range(k)]
    assert (1+sum(c*t for c,t in zip(a,y)))%F == 0
    assert all((t**2*(x+h))%F == one for t,h in zip(y,b))
    z = [(t**3)%F for t in y]
    M = [(x**d*t)%F for t in z for d in range(4)]
    N = [one]+[(t**(2*r))%F for t in y for r in range(1,4)]
    N += [(x**d*t*s)%F for j,t in enumerate(z) for s in z[:j] for d in range(4)]
    ranks = [polynomial_matrix_rank(q,n,p) for q in (M,N)]
    print(f"mod {p}: ranks {ranks} in {len(M)}, {len(N)} columns")
    assert ranks == [len(M), len(N)-1] == [20,55]
    partials = [(U*t)%F for t in y+z]
    span = nmod_mat([[int(v[i]) for i in range(n)] for v in partials],p)
    rref,rank = span.rref()
    assert rank == 2*k
    data = recover(F,[nmod_poly([int(v) for v in row],p) for row in rref.tolist()])
    assert data == {h%p:c**2%p for h,c in zip(b,a)}
    print("Recovered (shift, squared weight) from the tangent space:", sorted(data.items()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check()
