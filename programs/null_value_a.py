"""Eigenvalues of the Jacobi matrices C_30, C_31, C_32 near 1.16035627 (first program: ball arithmetic, counting of pivots).

C_M acts on l^2(N >= 0), has diagonal zero and the off-diagonal entries c_N(M) = o_N (N+M+1)^(1/2) / (d_N d_(N+1))^(1/2), with
d_N and o_N = 2^(3/4) |beta_N| from the closed forms of the paper (equations for beta_N and d_N).
For N >= 64 and 0 <= M <= 47 the paper proves 0 < c_N(M) <= 0.3421.

For s > 0.69 the number of eigenvalues of C_M above s is the number of negative pivots of s - C_M, where the rows N >= 65 enter the
last pivot through c_64^2 times a number in [1/(s+0.6842), 1/(s-0.6842)].
"""
from flint import arb, ctx

ctx.prec = 200
TAIL, N0 = arb('0.3421'), 64
bad = 0


def check(text, ok):
    global bad
    bad += not ok
    print(('ok      ' if ok else 'FAILED  ') + text)


def fourth_root(n):
    return arb(n).sqrt().sqrt()


def numbers(last, shift=0):
    """d_N and o_N for N <= last; shift = 1 is a control: (2N+2)^(1/2) in place of (2N+1)^(1/2) in d_N"""
    v, w = fourth_root, lambda n: fourth_root(2 * (2 * n + 1))
    p = lambda n: (v(n + 1) - v(n)) * w(n) / 2
    d, o = [], []
    for N in range(last + 1):
        L = N + 1
        u1, u2 = arb(L).sqrt() * p(L - 1), arb(L).sqrt() * p(L)
        e1, e2 = u1 * (2 * L - 2) / (2 * L - 1), u2 * (2 * L + 2) / (2 * L + 1)
        sp = -(v(L + 1) - v(L)) * (u1 + e2) + (w(L) - v(L + 1)) * (u1 - u2) + (w(L) - v(L)) * (e1 - e2)
        sm = -(v(L) - v(L - 1)) * (u2 + e1) + (w(L - 1) - v(L - 1)) * (u1 - u2) + (w(L - 1) - v(L)) * (e1 - e2)
        beta = (u2 * sp - u1 * sm) / arb(L).sqrt()
        d.append(fourth_root(2) * arb(2 * N + 1 + shift).sqrt() * (v(N + 1) - v(N)) ** 3)
        o.append(fourth_root(8) * abs(beta))
    return d, o


def entries(M, table):
    d, o = table
    return [o[N] * arb(N + M + 1).sqrt() / (d[N] * d[N + 1]).sqrt() for N in range(N0 + 1)]


def above(c, s):
    """number of eigenvalues above s, or None if a pivot cannot be separated from zero"""
    e, count = s, 0
    for k in range(N0 + 1):
        if k == N0:
            e = e - c[N0] ** 2 * (1 / (s + 2 * TAIL)).union(1 / (s - 2 * TAIL))
        if e < 0:
            count += 1
        elif not e > 0:
            return None
        if k < N0:
            e = s - c[k] ** 2 / e
    return count


table = numbers(N0 + 1)
s0 = arb('1.1603562706')
print('d_0 .. d_3   ', [x.str(10, radius=False) for x in table[0][:4]])
print('o_0 .. o_3   ', [x.str(10, radius=False) for x in table[1][:4]])
check('d_N > 0 and o_N > 0 for N <= 65', all(x > 0 for x in table[0] + table[1]))
check('c_64(M) <= 0.3421 for M = 30, 31, 32, 47 (compare the lemma on the tail)', all(entries(M, table)[64] <= TAIL for M in (30, 31, 32, 47)))
c = {M: entries(M, table) for M in (30, 31, 32)}
small, wide = arb('1e-9'), arb('1.1e-6')
check('C_31 has two eigenvalues above s0 - 1e-9', above(c[31], s0 - small) == 2)
check('C_31 has one eigenvalue above s0 + 1e-9, so exactly one simple eigenvalue in between', above(c[31], s0 + small) == 1)
check('C_30 has one eigenvalue above both ends of s0 +- 1.1e-6', above(c[30], s0 - wide) == 1 == above(c[30], s0 + wide))
check('C_32 has two eigenvalues above both ends of s0 +- 1.1e-6', above(c[32], s0 - wide) == 2 == above(c[32], s0 + wide))

print('controls: wrong statements that have to be rejected')
wrong = entries(31, numbers(N0 + 1, shift=1))
check('with (2N+2)^(1/2) in d_N the interval s0 +- 1e-6 contains no eigenvalue', above(wrong, s0 - arb('1e-6')) == above(wrong, s0 + arb('1e-6')) is not None)
moved = s0 + arb('1e-7')
check('the interval s0 + 1e-7 +- 1e-9 contains no eigenvalue of C_31', above(c[31], moved - small) == above(c[31], moved + small) is not None)
print('RESULT ALL CHECKS PASSED' if not bad else 'RESULT %d FAILED' % bad)
