"""Independent of NumPy. Run with Python 3 from any directory, assertions on.

Reuse the outward-rounded nonic box. Only strict tests at its exact zero
are needed for the open conditions in Sextic-reach.md.
"""
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "algebraic" / "scripts"))
import nonic_five_cubic as c


def check_real_flag():
    box = c.certify(c.center, c.active)
    x, y, z, _, _, u, w, _ = c.unpack(box)
    prod, tr, det = c.mul, c.tr, c.det
    rows = [prod(y, y), prod(y, z), prod(z, z)]

    def check_rank(name, vectors):
        minor = det([a[:len(vectors)] for a in vectors])
        print(name, minor)
        assert minor.nonzero()

    check_rank("line", [c.one] + rows)
    check_rank("lift", rows + [prod(x, y), prod(x, z),
                                c.plus(prod(x, x), c.scale(c.one, -1))])
    check_rank("vectors", [u, y, z])
    check_rank("conic and quartic",
               [[tr(w, a) for a in (u, y)], [tr(w, w, w, a) for a in (u, y)]])
    v = c.plus(y, c.scale(z, -1))
    assert all(a.nonzero() for a in v)
    assert [a.lo > 0 for a in v[:5]] == [True, True, True, False, False]
    norm = tr(z, z, z, z, c.inverse(v))
    print("T(z^4/(y-z))", norm)
    assert norm.lo > 0
    # The four equations on w at the undisplaced template are exact.
    # p1,p3 follow by expansion, p2,p4 are in the certified system.
    powers = [c.one]
    for _ in range(11):
        powers.append(prod(powers[-1], w))
    e = [c.iv(1)]
    for k in range(1, 12):
        e.append(sum((-1)**(j-1)*e[k-j]*tr(powers[j])
                     for j in range(1, k+1))*c.iv(Fraction(1, k)))
    assert all(a.lo <= 0 <= a.hi for a in e[1:5] + e[10:])
    assert all(a.nonzero() for a in e[5:10])
    print("Template after two zero slots, nonzero degrees",
          [11-k for k, a in enumerate(e) if a.nonzero()])


def newton(n, killed):
    # Exact monomial dictionary. Exponent j in a monomial denotes p_j.
    elementary = [{(): Fraction(1)}]
    for k in range(1, n+1):
        poly = {}
        for j in range(1, k+1):
            if j in killed:
                continue
            for m, q in elementary[k-j].items():
                key = tuple(sorted((*m, j)))
                poly[key] = poly.get(key, 0) + (-1)**(j-1)*q/k
        elementary.append({m: q for m, q in poly.items() if q})
    return elementary


def check_endpoints():
    for n, kills, pad_to, expected in [
        (11, {1, 2, 3, 4}, 11, [11, 6, 5, 4, 3, 2, 1, 0]),
        (11, {1, 3, 5}, 12, [12, 10, 8, 6, 5, 4, 3, 2, 1]),
        (12, {1, 3, 5}, 12, [12, 10, 8, 6, 5, 4, 3, 2, 1, 0]),
        (11, {1, 3, 5, 7}, 12, [12, 10, 8, 6, 4, 3, 2, 1]),
        (12, {1, 3, 5, 7}, 12, [12, 10, 8, 6, 4, 3, 2, 1, 0]),
    ]:
        e = newton(n, kills)
        degrees = [pad_to-j for j, p in enumerate(e) if p]
        print("n =", n, "zero traces", sorted(kills), "degrees after padding", degrees)
        assert degrees == expected
        if kills == {1, 3, 5}:
            assert e[7] == {(7,): Fraction(1, 7)}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check_real_flag()
    check_endpoints()
