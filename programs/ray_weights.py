"""Numbers for the sections on vertices of higher valence, in floating point (mpmath, 30 digits). Not used in any proof.

(1) <Phi,Phi> for the null vector with <Phi,D Phi> = 1, and the time in which the classical motion on the ray goes from j_0 to infinity,
    8 <Phi,Phi> / (3 |g_0 rho|) j_0^(-3/4), for V = |Q|^(1/2), b = 1 and lapse 1.
(2) The ray for loops with weights: it persists, and the exchange of the edges 1 and 2 gives the ray with the opposite sign of g_0.
(3) Class sizes (2,1,1) and (1,1,2): the ray as a function of the relative holonomy w = exp(i t sigma_z) of two tangent edges. The derivative
    of the phase of the packet is j c with c = -2x/n_1 and c = 2/n_3.
"""
from mpmath import mp, mpf, mpc, findroot, diff, re, im, exp, sqrt, quad

mp.dps = 30
bad = 0


def check(text, ok):
    global bad
    bad += not ok
    print(('ok      ' if ok else 'FAILED  ') + text)


def volumes(n):
    """v_N, w_N and Delta_N"""
    q = lambda y: sqrt(sqrt(mpf(y)))
    return [q(k) for k in range(n + 2)], [q(4 * k + 2) for k in range(n + 2)]


def null_vector(n, M=31):
    """eigenvalue of C_M nearest to 1.16035627 and <Phi,Phi>, from the first n sites"""
    v, w = volumes(n)
    D = [v[k + 1] - v[k] for k in range(n + 1)]
    p = [D[k] * w[k] / 2 for k in range(n + 1)]
    d = [2 ** mpf('0.25') * sqrt(mpf(2 * k + 1)) * D[k] ** 3 for k in range(n)]
    o = []
    for k in range(n - 1):
        L = k + 1
        u1, u2 = p[L - 1], p[L]                      # the two factors sqrt(L) cancel against 1/sqrt(L) up to one sqrt(L)
        e1, e2 = u1 * mpf(2 * L - 2) / (2 * L - 1), u2 * mpf(2 * L + 2) / (2 * L + 1)
        plus = -D[L] * (u1 + e2) + (w[L] - v[L + 1]) * (u1 - u2) + (w[L] - v[L]) * (e1 - e2)
        minus = -D[L - 1] * (u2 + e1) + (w[L - 1] - v[L - 1]) * (u1 - u2) + (w[L - 1] - v[L]) * (e1 - e2)
        o.append(2 ** mpf('0.75') * sqrt(mpf(L)) * abs(u2 * plus - u1 * minus))
    c = [o[k] * sqrt(mpf(k + M + 1)) / sqrt(d[k] * d[k + 1]) for k in range(n - 1)]
    # shooting from the left and from the right is unstable in one direction only: solve (C - s) f = 0 by inverse iteration
    s, f = mpf('1.1603562706'), [mpf(1)] * n
    for _ in range(4):
        shift, piv, rhs = s + mpf('1e-14'), [], list(f)
        for k in range(n):
            e = -shift - (c[k - 1] ** 2 / piv[-1] if k else 0)
            if k:
                rhs[k] -= c[k - 1] / piv[-1] * rhs[k - 1]
            piv.append(e)
        g = [mpf(0)] * n
        for k in reversed(range(n)):
            g[k] = (rhs[k] - (c[k] * g[k + 1] if k < n - 1 else 0)) / piv[k]
        r = sqrt(sum(y * y for y in g))
        f = [y / r for y in g]
        s = 2 * sum(c[k] * f[k] * f[k + 1] for k in range(n - 1))
    return s, sum(f[k] ** 2 / d[k] for k in range(n))


def parts(t1, t2, x, A):
    """kappa, gamma_z, Lambda, s on the commuting family, theta_3 = 0; A = complex numbers for the (weighted) arcs 12, 23, 31"""
    z = [A[0] * exp(mpc(0, t1 - t2)), A[1] * exp(mpc(0, t2)), A[2] * exp(mpc(0, -t1))]
    k = re(z[0]) - x * re(z[1]) - (1 - x) * re(z[2])
    g = 2 * sum(im(y) for y in z)
    Y = (x - mpf(1) / 2) * g + (1 - x) * im(z[1]) - x * im(z[2])
    La = k * k + Y * Y + 2 * x * (1 - x) * g * im(z[0])
    return k, g, La, k / sqrt(La)


def ray(A, start, s0):
    s = lambda a, b, x: parts(a, b, x, A)[3]
    eq = lambda a, b, x: [(1 - x) * diff(s, (a, b, x), (1, 0, 0)) - x * diff(s, (a, b, x), (0, 1, 0)), diff(s, (a, b, x), (0, 0, 1)), s(a, b, x) - s0]
    r = findroot(eq, start, tol=mpf('1e-20'))
    a, b, x = r[0], r[1], r[2]
    _, g, La, _ = parts(a, b, x, A)
    return a, b, x, (x * (1 - x)) ** mpf('0.25') * g * sqrt(La), diff(s, (a, b, x), (1, 0, 0)) / x


s0, norm = null_vector(120)
s1, norm1 = null_vector(200)
print('s_0 =', mp.nstr(s0, 15), '  <Phi,Phi> =', mp.nstr(norm, 8))
check('s_0 = 1.16035627059864534886 (value of null_value_c.py) within 1e-13 and <Phi,Phi> = 657.8 to the digits shown, the same with 120 and 200 sites',
      abs(s0 - mpf('1.16035627059864534886')) < mpf('1e-13') and abs(norm - norm1) < mpf('1e-6') and abs(norm - mpf('657.8')) < mpf('0.05'))

one = [mpf(1), exp(mpc(0, '1.6')), mpf(1)]
L = ray(one, (mpf('-2.4014'), mpf('-1.3042'), mpf('0.4973')), s0)
print('ray: theta_1, theta_2, x, g_0, rho =', *[mp.nstr(y, 9) for y in L])
check('the ray is that of the proposition', abs(L[0] + mpf('2.4014417')) < mpf('1e-7') and abs(L[1] + mpf('1.3041774')) < mpf('1e-7') and abs(L[2] - mpf('0.4972891')) < mpf('1e-7') and abs(L[4] - mpf('10.007')) < mpf('1e-3'))
v = abs(L[3] * L[4]) / (2 * norm)
time = 1 / v * quad(lambda y: y ** mpf('-1.75'), [1, mp.inf])
print('velocity: dj/dt =', mp.nstr(v, 5), 'j^(7/4);  time to infinity =', mp.nstr(time, 5), 'j_0^(-3/4)')
check('the time is 8 <Phi,Phi> / (3 |g_0 rho|) = 5.4 thousand to two digits', abs(time - 8 * norm / (3 * abs(L[3] * L[4]))) < mpf('1e-8') and 5350 < time < 5450)

print('weights')
for r, l in (((1, '0.99', '0.98'), '1.6'), (('0.985', 1, '0.995'), '1.605'), (('0.99', '0.985', '0.99'), '1.595')):
    r = [mpf(y) for y in r]
    P = ray([r[0], r[1] * exp(mpc(0, l)), r[2]], L[:3], s0)
    # renaming of the edges 1 and 2 with their arcs: 12 -> 21, 23 -> 13, 31 -> 32, inverse arcs are complex conjugate numbers
    s = lambda a, b, x: parts(a, b, x, [r[0], r[2], r[1] * exp(mpc(0, '-' + l))])[3]
    P2 = (P[1], P[0], 1 - P[2])
    _, g2, La2, _ = parts(*P2, [r[0], r[2], r[1] * exp(mpc(0, '-' + l))])
    ok = abs(s(*P2) - s0) < mpf('1e-15') and abs(diff(s, P2, (0, 0, 1))) < mpf('1e-8') and abs(diff(s, P2, (1, 0, 0)) / P2[2] - P[4]) < mpf('1e-8') and g2 * parts(*P[:3], [r[0], r[1] * exp(mpc(0, l)), r[2]])[1] < 0
    check('weights %s, l = %s: ray with g_0 = %s, rho = %s; the exchange gives the same rho and the other sign of g_0'
          % ([mp.nstr(y, 4) for y in r], l, mp.nstr(P[3], 5), mp.nstr(P[4], 6)), ok and P[3] > 0 and P[4] > 5)

print('two tangent edges, relative holonomy exp(i t sigma_z)')
t = mpf('1e-6')
f = lambda y: (1 + exp(mpc(0, y))) / 2                # mean value of the arcs of two edges
R = {}
for name, arcs in (('(2,1,1)', lambda y: [f(y), one[1], f(-y)]), ('(1,1,2)', lambda y: [mpf(1), one[1] * f(-y), f(y)])):
    a, b = ray(arcs(t), L[:3], s0), ray(arcs(-t), L[:3], s0)
    R[name] = 2 * (L[2] * (a[0] - b[0]) + (1 - L[2]) * (a[1] - b[1])) / (2 * t)
    print('class sizes', name, ' c =', mp.nstr(R[name], 9))
check('c = -2 x / n_1 for class sizes (2,1,1)', abs(R['(2,1,1)'] + L[2]) < mpf('1e-6'))
check('c = 2 / n_3 for class sizes (1,1,2)', abs(R['(1,1,2)'] - 1) < mpf('1e-6'))

print('controls: wrong statements that have to be rejected')
check('without the factor <Phi,Phi> the time would be 8.2, outside of the interval', not 5350 < time / norm < 5450)
check('c = -2 x for class sizes (2,1,1) is wrong', abs(R['(2,1,1)'] + 2 * L[2]) > mpf('0.1'))
check('a ray on the level s_0 is not a ray on the level s_0 + 0.001', abs(ray(one, L[:3], s0 + mpf('1e-3'))[2] - L[2]) > mpf('1e-6'))
print('RESULT ALL CHECKS PASSED' if not bad else 'RESULT %d FAILED' % bad)
