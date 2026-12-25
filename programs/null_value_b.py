"""Eigenvalues of the Jacobi matrices C_30, C_31, C_32 near 1.16035627 (second program: integers only, test vectors, no pivots).

All numbers are intervals [a, b] / 10^40 with integers a, b; roots are integer square roots, rounded down and up.
The sites N = 0, 1 are eliminated: for 0 < s < c_0, s is an eigenvalue of C_M if and only if it is an eigenvalue of
    A(s) = (C_M on the sites N >= 2) + g(s) |2><2|,    g(s) = c_1^2 / (s - c_0^2/s),
and A(s) - s is strictly decreasing in s.
(+)  A positive vector f with (A(s) f)_N < s f_N for all N >= 2 proves that the largest eigenvalue of A(s) is less than s.
(-)  A finite vector with <f, A(s) f> > s <f, f> proves that it is greater than s.
(2)  (+) with one site removed proves that the second eigenvalue of A(s) is less than s (interlacing).
Tail: f_N = f_64 2^(64-N) for N > 64, and c_N(M) <= 0.3421 for N >= 64, M <= 47 (lemma of the paper).
The test vectors come from floating point; every inequality is decided with integers.
"""
from fractions import Fraction as Fr
from math import isqrt

S, N0 = 10 ** 40, 64
bad = 0


def check(text, ok):
    global bad
    bad += not ok
    print(('ok      ' if ok else 'FAILED  ') + text)


class I:
    __slots__ = ('a', 'b')

    def __init__(s, a, b=None):
        s.a, s.b = a, a if b is None else b

    def __add__(s, o):
        return I(s.a + o.a, s.b + o.b)

    def __neg__(s):
        return I(-s.b, -s.a)

    def __sub__(s, o):
        return s + (-o)

    def __mul__(s, o):
        q = (s.a * o.a, s.a * o.b, s.b * o.a, s.b * o.b)
        return I(min(q) // S, -((-max(q)) // S))

    def inv(s):
        assert s.a > 0 or s.b < 0
        q = (S * S // s.a, S * S // s.b, -(-S * S // s.a), -(-S * S // s.b))
        return I(min(q), max(q))

    def sqrt(s):
        assert s.a >= 0
        return I(isqrt(s.a * S), isqrt(s.b * S) + 1)


def fr(p, q=1):
    return I(p * S // q, -((-p * S) // q))


def root4(n):
    return fr(n).sqrt().sqrt()


def numbers(last, shift=0):
    """d_N and o_N; beta_N in an expanded form that differs from the one in the other program"""
    d, o = [], []
    one, two, half = fr(1), fr(2), fr(1, 2)
    for N in range(last + 1):
        L = N + 1
        V0, V1, V2 = root4(L - 1), root4(L), root4(L + 1)
        X, Y = root4(2 * (2 * L + 1)), root4(2 * (2 * L - 1))
        P, p = (V2 - V1) * X * half, (V1 - V0) * Y * half
        e1, e2 = fr(2 * L - 2, 2 * L - 1), fr(2 * L + 2, 2 * L + 1)
        b = -(P * P * ((one + e2) * X + (e2 - one) * V2 - two * e2 * V1)) - p * p * ((one + e1) * Y - two * e1 * V1 - (one - e1) * V0)
        b = b + p * P * ((one + e1) * X - two * V2 + (one - e1) * V1 + (one + e2) * Y - two * V0 + (one - e2) * V1)
        b = b * fr(L).sqrt() * root4(8)
        o.append(b if b.a > 0 else -b)
        assert o[-1].a > 0
        q = V1 - V0
        d.append(root4(2) * fr(2 * N + 1 + shift).sqrt() * q * q * q)
        assert d[-1].a > 0
    return d, o


def entries(M, table):
    d, o = table
    return [o[N] * fr(N + M + 1).sqrt() * (d[N] * d[N + 1]).sqrt().inv() for N in range(N0 + 1)]


def first(c, s):
    return c[1] * c[1] * (s - c[0] * c[0] * s.inv()).inv()


fl = lambda x: x.a / S


def solve(c, s, g, skip=None):
    """floating point: (s - A) f = r on the sites 2..64"""
    st = [k for k in range(2, N0 + 1) if k != skip]
    D = [s - (g if k == 2 else 0) - (c[N0] / 2 if k == N0 else 0) for k in st]
    E = [c[st[i]] if st[i + 1] == st[i] + 1 else 0. for i in range(len(st) - 1)]
    r = [2.0 ** -(k / 2) for k in st]
    for i in range(1, len(st)):
        m = E[i - 1] / D[i - 1]
        D[i] -= m * E[i - 1]
        r[i] += m * r[i - 1]
    f = [0.] * len(st)
    f[-1] = r[-1] / D[-1]
    for i in range(len(st) - 2, -1, -1):
        f[i] = (r[i] + E[i] * f[i + 1]) / D[i]
    return dict(zip(st, f))


def plus(c, s, skip=None):
    f = solve([fl(x) for x in c], fl(s), fl(first(c, s)), skip)
    if min(f.values()) <= 0:
        return False
    F = {k: fr(*x.as_integer_ratio()) for k, x in f.items()}
    z, g, top = fr(0), first(c, s), fr(3421, 10000)
    F[N0 + 1] = F[N0] * fr(1, 2)
    for k in range(2, N0 + 1):
        if k in F:
            left = s * F[k] - (F.get(k - 1, z) * c[k - 1] if k > 2 else z) - F.get(k + 1, z) * c[k] - (g * F[k] if k == 2 else z)
            if not left.a > 0:
                return False
    return (s - top * fr(5, 2)).a > 0 and c[N0].b <= top.a


def minus(c, s, move=.02):
    cf = [fl(x) for x in c]
    f = solve(cf, fl(s) + move, fl(first(c, s)))
    st = sorted(f)
    E = [cf[k] for k in st[:-1]]
    for _ in range(60):
        D = [fl(s) + move - (fl(first(c, s)) if k == 2 else 0) for k in st]
        r = [f[k] for k in st]
        for i in range(1, len(st)):
            m = E[i - 1] / D[i - 1]
            D[i] -= m * E[i - 1]
            r[i] += m * r[i - 1]
        x = [0.] * len(st)
        x[-1] = r[-1] / D[-1]
        for i in range(len(st) - 2, -1, -1):
            x[i] = (r[i] + E[i] * x[i + 1]) / D[i]
        q = max(abs(t) for t in x)
        f = {k: t / q for k, t in zip(st, x)}
    F = {k: fr(*x.as_integer_ratio()) for k, x in f.items()}
    q, nn, g = fr(0), fr(0), first(c, s)
    for k in F:
        nn = nn + F[k] * F[k]
        q = q + (g * F[k] * F[k] if k == 2 else fr(0)) + (fr(2) * c[k] * F[k] * F[k + 1] if k + 1 in F else fr(0))
    return (q - s * nn).a > 0


num = lambda t: fr(t.numerator, t.denominator)
s0, small, wide = Fr(11603562706, 10 ** 10), Fr(1, 10 ** 9), Fr(11, 10 ** 7)
table = numbers(N0 + 1)
c = {M: entries(M, table) for M in (30, 31, 32)}
check('0 < s0 < c_0(M) for M = 30, 31, 32', all(c[M][0].a > num(s0 + 1).a for M in c))
check('M = 31: largest eigenvalue of A(s) above s at s = s0 - 1e-9', minus(c[31], num(s0 - small)))
check('M = 31: largest eigenvalue of A(s) below s at s = s0 + 1e-9', plus(c[31], num(s0 + small)))
check('M = 31: second eigenvalue of A(s) below s at s = s0 - 1e-9, so exactly one simple eigenvalue', any(plus(c[31], num(s0 - small), skip=k) for k in (4, 5, 3, 6)))
check('M = 30: largest eigenvalue of A(s) below s at s = s0 - 1.1e-6, so no eigenvalue above that', plus(c[30], num(s0 - wide)))
check('M = 32: largest eigenvalue of A(s) above s at s = s0 + 1.1e-6', any(minus(c[32], num(s0 + wide), m) for m in (.02, .1, .2, .3)))
check('M = 32: second eigenvalue of A(s) below s at s = s0 - 1.1e-6, so no eigenvalue in between', any(plus(c[32], num(s0 - wide), skip=k) for k in (5, 4, 6, 3, 7, 8, 2)))

print('controls: wrong statements that have to be rejected')
w = entries(31, numbers(N0 + 1, shift=1))
check('with (2N+2)^(1/2) in d_N the two tests for M = 31 do not both hold', not (minus(w, num(s0 - small)) and plus(w, num(s0 + small))))
check('the two tests for M = 31 do not both hold for the centre s0 + 1e-7', not (minus(c[31], num(s0 + 100 * small - small)) and plus(c[31], num(s0 + 100 * small + small))))
check('the test (+) does not hold for M = 32 at s0', not plus(c[32], num(s0)))
print('RESULT ALL CHECKS PASSED' if not bad else 'RESULT %d FAILED' % bad)
