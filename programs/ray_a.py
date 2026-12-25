"""The fixed ray and its frequencies (first program: ball arithmetic, raw definitions only).

Input: the loops g12 = h1 h2^-1, g23 = h2 L, g31 = h1^-1 (h3 = 1, L = exp(i l sigma_z)), g = c + i v.sigma, and
  gamma = 2(v12+v23+v31), gamma' = 2(xb v23 - x v31), e = +-gamma/|gamma|, xb = 1-x,
  kappa = c12 - x c23 - xb c31, Y = (x-1/2) gamma + gamma'/2, Lambda = kappa^2 + Y_e^2 + 2 x xb gamma_e v12_e, s = kappa Lambda^(-1/2),
  alpha = e.(x om1 + xb om2), dh_i h_i^-1 = i om_i.sigma.
Seven coordinates: h_i = exp(i v_i.sigma) diag(e^(i th_i), e^(-i th_i)), i = 1, 2, and x; the angle l is an eighth variable.
All functions are second order jets, so derivatives are exact up to rounding, which the balls contain.
1. Krawczyk test for  xb ds/dth1 - x ds/dth2 = 0, ds/dx = 0, s = s0,  for all l and s0 in given balls.
2. Linear part J of the field Y with alpha(Y) = -(s-s0), i_Y d alpha = ds - rho alpha, divided by rho, as a ball matrix. It splits into a
   block of the four transversal variables and a block of three. With f4(w) = det(i w - 1/2 - J4) = (w2^2-w^2)(w3^2-w^2) and
   f3(w) = det(i w - 1/2 - J3)/(i w + 1/2) = w1^2 - w^2 the signs of f4 and f3 at a few points prove that the frequencies are real.
"""
from flint import acb, acb_mat, arb, arb_mat, ctx

ctx.prec = 200
A, n = arb, 8
NZ = [(i, j) for i in range(n) for j in range(i, n)]
bad = 0


def check(text, ok):
    global bad
    bad += not ok
    print(('ok      ' if ok else 'FAILED  ') + text)


class J:
    """value, gradient, second derivatives"""
    __slots__ = ('v', 'g', 'h')

    def __init__(s, v, g=None, h=None):
        s.v, s.g, s.h = A(v), g or [A(0)] * n, h or {k: A(0) for k in NZ}

    def __add__(s, o):
        o = o if isinstance(o, J) else J(o)
        return J(s.v + o.v, [a + b for a, b in zip(s.g, o.g)], {k: s.h[k] + o.h[k] for k in NZ})
    __radd__ = __add__

    def __neg__(s):
        return J(-s.v, [-a for a in s.g], {k: -s.h[k] for k in NZ})

    def __sub__(s, o):
        return s + (-(o if isinstance(o, J) else J(o)))

    def __rsub__(s, o):
        return (-s) + o

    def __mul__(s, o):
        o = o if isinstance(o, J) else J(o)
        return J(s.v * o.v, [a * o.v + s.v * b for a, b in zip(s.g, o.g)],
                 {(i, j): s.h[i, j] * o.v + s.v * o.h[i, j] + s.g[i] * o.g[j] + s.g[j] * o.g[i] for i, j in NZ})
    __rmul__ = __mul__

    def fn(s, a, b, c):
        return J(a, [b * x for x in s.g], {(i, j): b * s.h[i, j] + c * s.g[i] * s.g[j] for i, j in NZ})

    def rsq(s):
        r = 1 / s.v.sqrt()
        return s.fn(r, -r / (2 * s.v), 3 * r / (4 * s.v ** 2))

    def d(s, i, j):
        return s.h[min(i, j), max(i, j)]


def qmul(a, b):
    """product of c + i v.sigma"""
    return [a[0] * b[0] - a[1] * b[1] - a[2] * b[2] - a[3] * b[3]] + [
        a[0] * b[i] + b[0] * a[i] - (a[1 + (i % 3)] * b[1 + ((i + 1) % 3)] - a[1 + ((i + 1) % 3)] * b[1 + (i % 3)]) for i in (1, 2, 3)]


qinv = lambda a: [a[0], -a[1], -a[2], -a[3]]
dot = lambda a, b: a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
cross = lambda a, b: [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]
var = lambda i, v=0: J(v, [A(1) if k == i else A(0) for k in range(n)])


def data(l, th1, th2, x0, sign=1):
    """sign = -1 is a control: wrong sign of the last term of Lambda"""
    v1, v2, x = [var(i) for i in range(3)], [var(3 + i) for i in range(3)], var(6, x0)
    y = 1 - x
    near = lambda v: [1 - A('0.5') * dot(v, v)] + v
    diag = lambda t: [J(A(t).cos()), J(0), J(0), J(A(t).sin())]
    h1, h2 = qmul(near(v1), diag(th1)), qmul(near(v2), diag(th2))
    lj = var(7, l)
    L = [lj.fn(lj.v.cos(), -lj.v.sin(), -lj.v.cos()), J(0), J(0), lj.fn(lj.v.sin(), lj.v.cos(), -lj.v.sin())]
    g12, g23, g31 = qmul(h1, qinv(h2)), qmul(h2, L), qinv(h1)
    ga = [2 * (g12[i] + g23[i] + g31[i]) for i in (1, 2, 3)]
    gp = [2 * (y * g23[i] - x * g31[i]) for i in (1, 2, 3)]
    r = dot(ga, ga).rsq() * (1 if ga[2].v > 0 else -1)
    e = [t * r for t in ga]
    gz, kappa = dot(ga, e), g12[0] - x * g23[0] - y * g31[0]
    Yz = (x - A('0.5')) * gz + A('0.5') * dot(gp, e)
    La = kappa * kappa + Yz * Yz + sign * 2 * (x * y * gz * dot(g12[1:], e))
    al = []
    for v, wt in ((v1, x), (v2, y)):          # om = dv - v x dv + O(v^2)
        c = cross(e, v)
        al += [wt * (e[k] - c[k]) for k in range(3)]
    return kappa * La.rsq(), al + [J(0)], La, gz, x, y


def equations(l, s0, X, cols=(2, 5, 6), **k):
    s, al, La, gz, x, y = data(l, *X, **k)
    F = [y.v * s.g[2] - x.v * s.g[5], s.g[6], s.v - s0]
    D = [[y.v * s.d(2, c) - x.v * s.d(5, c) - ((s.g[2] + s.g[5]) if c == 6 else 0) for c in cols], [s.d(6, c) for c in cols], [s.g[c] for c in cols]]
    return F, D


mid = lambda x: A(x.mid())
mat = lambda rows: arb_mat(3, 3, [t for r in rows for t in r])


def newton(l, s0, X, it=30, **k):
    for _ in range(it):
        F, D = equations(l, s0, X, **k)
        st = mat([[mid(t) for t in r] for r in D]).inv() * arb_mat(3, 1, [mid(t) for t in F])
        X = [mid(X[i] - st[i, 0]) for i in range(3)]
    return X


def F_all_l(l, s0, X, **k):
    """F at the point X for all l in the ball, by the mean value theorem"""
    F0, D = equations(mid(l), s0, X, **k)[0], equations(l, s0, X, cols=(7,), **k)[1]
    return [F0[i] + D[i][0] * (l - mid(l)) for i in range(3)]


def krawczyk(l, s0, X):
    F, D0 = F_all_l(l, s0, X), equations(mid(l), s0, X)[1]
    Yi = mat([[mid(t) for t in r] for r in D0]).inv()
    Yi = arb_mat(3, 3, [mid(Yi[i, j]) for i in range(3) for j in range(3)])
    step = Yi * arb_mat(3, 1, F)
    rad = [1.2 * float(abs(step[i, 0]).upper()) for i in range(3)]
    one = arb_mat(3, 3, [1 if i == j else 0 for i in range(3) for j in range(3)])
    for _ in range(8):
        B = [X[i] + A(0, rad[i]) for i in range(3)]
        K = arb_mat(3, 1, X) - step + (one - Yi * mat(equations(l, s0, B)[1])) * arb_mat(3, 1, [B[i] - X[i] for i in range(3)])
        if all(B[i].contains_interior(K[i, 0]) for i in range(3)):
            return [K[i, 0] for i in range(3)], B
        rad = [1.5 * t for t in rad]
    return None, None


def excluded(l, s0, X, B, **k):
    """proof that the box B contains no solution: one of the three functions has no zero on it"""
    F, D = F_all_l(l, s0, X, **k), equations(l, s0, B, **k)[1]
    G = [F[i] + sum((D[i][j] * (B[j] - X[j]) for j in range(3)), A(0)) for i in range(3)]
    return any(not t.contains(0) for t in G)


TB, FB = (0, 1, 3, 4), (2, 5, 6)


def linear(l, s0, X):
    s, al, La, gz, x, y = data(l, *X)
    rho = s.g[2] / al[2].v
    dal = lambda a, b: al[b].g[a] - al[a].g[b]
    rhs = lambda b, j: s.d(b, j) - rho * al[b].g[j]
    split = all(float(abs(t).upper()) == 0 for a in TB for b in FB for t in (dal(a, b), rhs(a, b), rhs(b, a)))
    split = split and all(float(abs(s.g[a]).upper()) == 0 and float(abs(al[a].v).upper()) == 0 for a in TB)
    Y4 = arb_mat(4, 4, [dal(a, b) for b in TB for a in TB]).solve(arb_mat(4, 4, [rhs(b, j) for b in TB for j in TB]))
    M, R = arb_mat(4, 4), arb_mat(4, 3)
    for p, b in enumerate(FB):
        M[0, p + 1], M[p + 1, 0] = al[b].v, al[b].v
        for q, a in enumerate(FB):
            M[p + 1, q + 1], R[p + 1, q] = dal(a, b), rhs(b, a)
        R[0, p] = -s.g[b]
    Z = M.solve(R)
    J4 = arb_mat(4, 4, [Y4[i, j] / rho for i in range(4) for j in range(4)])
    J3 = arb_mat(3, 3, [Z[i + 1, j] / rho for i in range(3) for j in range(3)])
    return J4, J3, split, rho, La.v, gz.v, x.v


def det(Jr, w):
    m, z = Jr.nrows(), acb(A('-0.5'), A(w))
    d = (acb_mat(m, m, [z if i == j else acb(0) for i in range(m) for j in range(m)]) - acb_mat(Jr)).det()
    return d / (z + 1) if m == 3 else d


sg = lambda t: 1 if t.real > 0 else -1 if t.real < 0 else 0


def frequencies(l, s0, box):
    J4, J3, split, rho, La, gz, x = linear(l, s0, box)
    f4, f3 = [det(J4, w) for w in ('0.25', '0.5', '0.9')], [det(J3, w) for w in ('0.4', '0.55')]
    print('        f4 at .25 .5 .9:', [t.real.str(3) for t in f4], ' f3 at .4 .55:', [t.real.str(3) for t in f3])
    return split and [sg(t) for t in f4] == [1, -1, 1] and [sg(t) for t in f3] == [1, -1], rho, La, gz, x


start = [A('-2.40144173567'), A('-1.30417738745'), A('0.497289121022')]
l, s0 = A('1.6') + A(0, 1e-9), A('1.1603562706') + A(0, 1e-9)
X = newton(A('1.6'), A('1.1603562706'), start)
K, B = krawczyk(l, s0, X)
check('for all |l-1.6| <= 1e-9, |s0-1.1603562706| <= 1e-9 there is exactly one fixed ray in the box', K is not None)
print('        box: th1 %s th2 %s x %s' % tuple(t.str(10) for t in B))
check('the box lies in th1 = -2.4014417, th2 = -1.3041774, x = 0.4972891, errors < 1e-7',
      all(bool(abs(b - A(c)) < A('1e-7')) for b, c in zip(B, ('-2.4014417', '-1.3041774', '0.4972891'))))
ok, rho, La, gz, x = frequencies(l, s0, K)
print('        rho %s Lambda %s gamma_z %s' % (rho.str(6), La.str(6), gz.str(6)))
check('Lambda = 0.09178 +- 1e-5, gamma_z = 0.15193 +- 1e-5, rho = 10.007 +- 1e-3, 0 < x < 1',
      bool(abs(La - A('0.09178')) < A('1e-5') and abs(gz - A('0.15193')) < A('1e-5') and abs(rho - A('10.007')) < A('1e-3') and x > 0 and x < 1))
check('three real non-zero frequencies, one in (.4,.55) in the family, one in (.25,.5) and one in (.5,.9) transversal', ok)

print('controls: wrong statements that have to be rejected')
check('for s0 larger by 1e-3 the box contains no solution', excluded(l, s0 + A('1e-3'), X, B))
check('with the wrong sign of the last term of Lambda the box contains no solution', excluded(l, s0, X, B, sign=-1))
Y = X
for k in range(1, 41):
    Y = newton(A('1.6'), A('1.1603562706') + (A('1.05899') - A('1.1603562706')) * k / 40, Y, it=6)
l2, s2 = A('1.6') + A(0, 1e-10), A('1.05899') + A(0, 1e-10)
K2, B2 = krawczyk(l2, s2, Y)
check('on the level 1.05899 (an eigenvalue of C_25) there is a ray, but the test of the frequencies does not hold', K2 is not None and not frequencies(l2, s2, K2)[0])
print('RESULT ALL CHECKS PASSED' if not bad else 'RESULT %d FAILED' % bad)
