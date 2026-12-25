"""The fixed ray and its frequencies (second program: another interval library, closed forms).

On the commuting family the three loops turn about one axis by the angles A = l - 2m, B = m + d, C = m - d, and with x = (1+eta)/2, xb = 1-x
  kappa = cos A - x cos B - xb cos C,  Lambda = kappa^2 + (sin A + x sin B + xb sin C)^2 - 4 x xb sin B sin C,  s = kappa Lambda^(-1/2),
  gamma_z = 2 (sin A + sin B + sin C),  alpha = dd - eta dm (up to a constant).
In terms of the angles of the paper: th1 = d - m, th2 = m + d - l.
Ray: s_eta = 0, s_m + eta s_d = 0, s = s0 (Krawczyk test over the variables m, d, eta).
Pair in the family: with V = d/dm + eta d/dd the frequency is  w1^2 = (s_eta,eta V^2 s - (s_eta,V + rho/2)^2)/rho^2.
Transversal pairs: second variation of s for h_i -> exp(i tau_i.sigma) h_i with tau_i orthogonal to the axis, on the plane where the axis is
kept; it is a Hermitian form Sig, the one-form gives a Hermitian form G, and the frequencies are the eigenvalues mu of the pencil (Sig, G)
divided by rho. They are real if det(Sig - mu G) = a mu^2 + b mu + c has a positive discriminant.
"""
import mpmath as mp
from mpmath import iv

iv.dps = mp.mp.dps = 30
I = iv.mpf
bad = 0


def check(text, ok):
    global bad
    bad += not ok
    print(('ok      ' if ok else 'FAILED  ') + text)


lo, hi = (lambda x: mp.mpf(x.a)), (lambda x: mp.mpf(x.b))
box = lambda c, r: I([mp.mpf(c) - mp.mpf(r), mp.mpf(c) + mp.mpf(r)])
show = lambda x: '[%s, %s]' % (mp.nstr(lo(x), 8), mp.nstr(hi(x), 8))
R3 = range(3)


class Jet:
    """value, gradient, second derivatives in (m, d, eta)"""

    def __init__(s, v, g=None, h=None):
        s.v, s.g, s.h = I(v), g or [I(0)] * 3, h or [[I(0)] * 3 for _ in R3]

    def __add__(s, o):
        o = o if isinstance(o, Jet) else Jet(o)
        return Jet(s.v + o.v, [a + b for a, b in zip(s.g, o.g)], [[s.h[i][j] + o.h[i][j] for j in R3] for i in R3])
    __radd__ = __add__

    def __neg__(s):
        return s * (-1)

    def __sub__(s, o):
        return s + (-o if isinstance(o, Jet) else Jet(-I(o)))

    def __rsub__(s, o):
        return (-s) + o

    def __mul__(s, o):
        o = o if isinstance(o, Jet) else Jet(o)
        return Jet(s.v * o.v, [s.g[i] * o.v + s.v * o.g[i] for i in R3],
                   [[s.h[i][j] * o.v + s.v * o.h[i][j] + s.g[i] * o.g[j] + s.g[j] * o.g[i] for j in R3] for i in R3])
    __rmul__ = __mul__

    def f(s, a, b, c):
        return Jet(a, [b * g for g in s.g], [[b * s.h[i][j] + c * s.g[i] * s.g[j] for j in R3] for i in R3])


def cos(x):
    c, s = iv.cos(x.v), iv.sin(x.v)
    return x.f(c, -s, -c)


def sin(x):
    c, s = iv.cos(x.v), iv.sin(x.v)
    return x.f(s, c, -s)


def inverse_root(x):
    r = 1 / iv.sqrt(x.v)
    return x.f(r, -r / (2 * x.v), 3 * r / (4 * x.v ** 2))


def s_jet(l, X, sign):
    m, d, e = [Jet(X[k], [I(1) if i == k else I(0) for i in R3]) for k in R3]
    A, B, C, x, y = Jet(l) - 2 * m, m + d, m - d, (1 + e) * I('0.5'), (1 - e) * I('0.5')
    kappa, N = cos(A) - x * cos(B) - y * cos(C), sin(A) + x * sin(B) + y * sin(C)
    La = kappa * kappa + N * N - sign * 4 * (x * y * (sin(B) * sin(C)))
    return kappa * inverse_root(La), La


def equations(l, s0, X, sign=1):
    s, La = s_jet(l, X, sign)
    g, h, e = s.g, s.h, I(X[2])
    F = [g[2], g[0] + e * g[1], s.v - s0]
    D = [[h[2][k] for k in R3], [h[0][k] + e * h[1][k] + (g[1] if k == 2 else 0) for k in R3], [g[k] for k in R3]]
    return F, D, s, La


mid_inverse = lambda D: mp.matrix([[mp.mpf(D[i][j].mid) for j in R3] for i in R3]) ** -1


def newton(l, s0, X):
    X = [mp.mpf(t) for t in X]
    for _ in range(12):
        F, D, *_r = equations(I(l), I(s0), [I(t) for t in X])
        st = mid_inverse(D) * mp.matrix([mp.mpf(f.mid) for f in F])
        X = [X[i] - st[i] for i in R3]
    return X


def krawczyk(l, s0, X0):
    F, D0, *_r = equations(l, s0, [I(t) for t in X0])
    Y = mid_inverse(D0)
    st = [sum((I(Y[i, k]) * F[k] for k in R3), I(0)) for i in R3]
    r = [1e-12 + 2 * max(abs(lo(z)), abs(hi(z))) for z in st]
    for _ in range(6):
        B = [box(X0[i], r[i]) for i in R3]
        D = equations(l, s0, B)[1]
        K = [I(X0[i]) - st[i] + sum((((1 if i == j else 0) - sum((I(Y[i, k]) * D[k][j] for k in R3), I(0))) * (B[j] - I(X0[j])) for j in R3), I(0)) for i in R3]
        if all(lo(K[i]) > lo(B[i]) and hi(K[i]) < hi(B[i]) for i in R3):
            return K, B
        r = [1.4 * t for t in r]
    return None, None


def excluded(l, s0, X0, B, sign=1):
    """proof that the box contains no solution: mean value form of one of the functions has no zero"""
    F, D = equations(l, s0, [I(t) for t in X0], sign)[0], equations(l, s0, B, sign)[1]
    G = [F[i] + sum((D[i][j] * (B[j] - I(X0[j])) for j in R3), I(0)) for i in R3]
    return any(lo(t) > 0 or hi(t) < 0 for t in G)


class Z:
    """complex intervals"""

    def __init__(s, r, i=0):
        s.r, s.i = I(r), I(i)

    def __add__(s, o):
        o = o if isinstance(o, Z) else Z(o)
        return Z(s.r + o.r, s.i + o.i)
    __radd__ = __add__

    def __neg__(s):
        return Z(-s.r, -s.i)

    def __sub__(s, o):
        return s + (-(o if isinstance(o, Z) else Z(o)))

    def __mul__(s, o):
        o = o if isinstance(o, Z) else Z(o)
        return Z(s.r * o.r - s.i * o.i, s.r * o.i + s.i * o.r)
    __rmul__ = __mul__

    def c(s):
        return Z(s.r, -s.i)


def pencil(l, X):
    m, d, eta = [I(t) for t in X]
    A, B, C, x, y = l - 2 * m, m + d, m - d, (1 + eta) / 2, (1 - eta) / 2
    ca, sa, cb, sb, cc, sc = iv.cos(A), iv.sin(A), iv.cos(B), iv.sin(B), iv.cos(C), iv.sin(C)
    kappa, N = ca - x * cb - y * cc, sa + x * sb + y * sc
    La = kappa ** 2 + N ** 2 - 4 * x * y * sb * sc
    r = iv.sqrt(La)

    def D(da, db, dc):
        dk = da.r - x * db.r - y * dc.r
        dL = 2 * kappa * dk + 2 * N * (da.i + x * db.i + y * dc.i) - 4 * x * y * (sb * dc.i + sc * db.i)
        return dk / r - kappa * dL / (2 * La * r)
    a, b, c, z, i1 = Z(ca, sa), Z(cb, sb), Z(cc, sc), Z(0), Z(0, 1)
    ph = [D(i1 * a, z, z), D(z, i1 * b, z), D(z, z, i1 * c)]
    ra = [D(a, z, z), D(z, b, z), D(z, z, c)]
    S = [[Z(0)] * 3 for _ in R3]
    for k, (i, j, w) in enumerate(((0, 1, a), (1, 2, b), (2, 0, c))):
        t = w.c() * w.c() * Z(0, -ph[k] / 2)
        S[i][j], S[j][i] = S[i][j] + t, S[j][i] + t.c()
        R = [Z(0)] * 3
        R[i], R[j] = w, -w.c()
        for p in R3:
            for q in R3:
                S[p][q] = S[p][q] - (R[p].c() * R[q]) * (ra[k] / 2)
    a1, a2, a3 = a - c.c(), b - a.c(), c - b.c()
    W, g = [[a3, Z(0)], [Z(0), a3], [-a1, -a2]], [x, y, I(-1)]
    on_plane = lambda M: [[sum((W[p][u].c() * M(p, q) * W[q][v] for p in R3 for q in R3), Z(0)) for v in range(2)] for u in range(2)]
    P, G = on_plane(lambda p, q: S[p][q]), on_plane(lambda p, q: Z(g[p]) if p == q else Z(0))
    det = lambda M: M[0][0].r * M[1][1].r - (M[0][1].r ** 2 + M[0][1].i ** 2)
    be = -(P[0][0].r * G[1][1].r + P[1][1].r * G[0][0].r - 2 * (P[0][1].r * G[0][1].r + P[0][1].i * G[0][1].i))
    return det(G), be, det(P)


def frequencies(L, S0, K):
    F, D, s, La = equations(L, S0, K)
    g, h, e = s.g, s.h, K[2]
    rho = g[1]
    VV = h[0][0] + 2 * e * h[0][1] + e * e * h[1][1]
    mixed = h[2][0] + e * h[2][1] + rho / 2
    w1 = (VV * h[2][2] - mixed * mixed) / rho ** 2
    gz = 2 * (iv.sin(L - 2 * K[0]) + iv.sin(K[0] + K[1]) + iv.sin(K[0] - K[1]))
    a, b, c = pencil(L, K)
    return w1, (b * b - 4 * a * c) / (a * a * rho ** 2), c / a / rho ** 2, rho, La.v, gz


L, S0 = box('1.6', '1e-8'), box('1.16035627', '1e-6')
X0 = newton(mp.mpf('1.6'), mp.mpf('1.16035627'), (1.348632173, -1.052809562, -.005421758326))
K, B = krawczyk(L, S0, X0)
check('for all |l-1.6| <= 1e-8, |s0-1.16035627| <= 1e-6 there is exactly one fixed ray in the box', K is not None)
print('        m %s d %s x %s' % (show(K[0]), show(K[1]), show((1 + K[2]) / 2)))
w1, disc, prod, rho, La, gz = frequencies(L, S0, K)
print('        rho %s Lambda %s gamma_z %s' % (show(rho), show(La), show(gz)))
print('        w1^2 %s (w2-w3)^2 %s w2 w3 %s' % (show(w1), show(disc), show(prod)))
check('pair in the family: w1^2 in [.223, .233]', lo(w1) > .223 and hi(w1) < .233)
check('transversal pairs: (w2-w3)^2 in [.139, .234] and w2 w3 in [.221, .232], so real, non-zero and different', lo(disc) > .139 and hi(disc) < .234 and lo(prod) > .221 and hi(prod) < .232)
check('Lambda > 0, gamma_z > 0, rho > 0, 0 < x < 1', lo(La) > 0 and lo(gz) > 0 and lo(rho) > 0 and abs(hi(K[2])) < 1 and abs(lo(K[2])) < 1)

print('controls: wrong statements that have to be rejected')
check('for s0 larger by 1e-3 the box contains no solution', excluded(L, S0 + I('1e-3'), X0, B))
check('with the wrong sign of the last term of Lambda the box contains no solution', excluded(L, S0, X0, B, sign=-1))
Y = X0
for k in range(1, 41):
    Y = newton(mp.mpf('1.6'), mp.mpf('1.16035627') + (mp.mpf('1.05899') - mp.mpf('1.16035627')) * k / 40, Y)
K2, B2 = krawczyk(box('1.6', '1e-9'), box('1.05899', '1e-9'), Y)
f2 = frequencies(box('1.6', '1e-9'), box('1.05899', '1e-9'), K2) if K2 else None
check('on the level 1.05899 (an eigenvalue of C_25) there is a ray, and the discriminant is negative: complex frequencies', f2 is not None and hi(f2[1]) < 0)
print('RESULT ALL CHECKS PASSED' if not bad else 'RESULT %d FAILED' % bad)
