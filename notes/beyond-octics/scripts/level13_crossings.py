"""Exact high-degree tests for Level13-crossings.md. Requires SymPy."""
import sympy as s

t, z, j, J = s.symbols('t z j J')


def residuals(f):
    r = s.Poly((t-z)*f, t)
    assert r.degree() == 15 and r.LC() == 1
    a = r.nth(14)/5
    b = (r.nth(13)-10*a**2)/5
    u = s.Poly(t**3+a*t**2+b*t, t, domain='EX')
    r = r.set_domain('EX') - u**5
    r -= u**4*r.nth(12)
    assert r.degree() <= 11
    return [s.factor(r.nth(i)) for i in (11, 10)]


def test():
    a = t**2+5*t+13
    b = t**4+7*t**3+20*t**2+19*t+1
    c = t**2+6*t+13
    h = t**6+10*t**5+46*t**4+108*t**3+122*t**2+38*t-1
    f = a*b**3-j*t
    assert s.expand(f-c*h**2+(j-1728)*t) == 0
    p, q = residuals(f)
    assert not (p.has(j) or q.has(j))
    assert s.gcd(p, q) == 1
    print('Direct residuals', p, q, 'gcd 1')
    w = (t**14-J*t**13+13*(t**12+t**2)+52*(t**10+t**4)
         +78*(t**8+t**6)+64*t/J+1)
    r, v = residuals(w)
    assert all(s.degree(a, z) == s.degree(a.subs(J, 2), z) for a in (r, v))
    assert s.gcd(r.subs(J, 2), v.subs(J, 2)) == 1
    print('Weber test at J=2: stable degrees, gcd 1')
    u = t**3+2*t**2+3*t
    planted = s.cancel((u**5-j*t**2-t)/t)
    assert all(a.subs(z, 0) == 0 for a in residuals(planted))
    assert s.expand(t*planted-u**5+j*t**2+t) == 0
    print('Planted control at z=0, support:', [m[0] for m in s.Poly(t*planted, t).monoms()])


if __name__ == '__main__':
    test()
