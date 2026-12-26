"""The weights of the paper, in exact rational arithmetic. Used by identities.py and flow.py."""
from fractions import Fraction as Q
from math import comb, factorial


def elementary(numbers):
    """e_0, e_1, ..., e_d of the given numbers."""
    e = [Q(1)] + [Q(0)] * len(numbers)
    for x in numbers:
        for k in range(len(numbers), 0, -1):
            e[k] += x * e[k - 1]
    return e


def without(numbers, *indices):
    return [x for i, x in enumerate(numbers) if i not in indices]


def mean(coefficients, M):
    """E g(Z) for the polynomial g with these coefficients and Z exponential with mean 1/M."""
    return sum(Q(factorial(k)) / Q(M) ** k * c for k, c in enumerate(coefficients))


def p_and_q(numbers, M):
    """E P(Z) and E Z P(Z) for P(t) = product of (1 + l t)."""
    e = elementary(numbers)
    return mean(e, M), mean([Q(0)] + e, M)


def kappa_tau_x(b, others, M):
    """Formula (2.1), with m = M + 1."""
    p, q = p_and_q(others, M)
    m = M + 1
    kappa = Q(m * m) / M * q
    tau = -Q(1, 2) + Q(m) / M * (p - b * q / 2)
    x = Q(b - 1) / 2 - Q(m) / M * (b - 1) * p + m * b * q / 2
    return kappa, tau, x


def series_product(f, g):
    return [sum(f[i] * g[r - i] for i in range(r + 1)) for r in range(min(len(f), len(g)))]


def b_and_c(n, s, length):
    """b_r and c_r of formula (3.3) for r < length, from the power series."""
    N = n - s + 1
    exponential = [Q((2 * n) ** i, factorial(i)) for i in range(length)]
    power = [Q((-1) ** i * comb(N, i)) for i in range(length)]
    geometric = [Q((i + 1) * 2 ** i) for i in range(length)]
    series = series_product(series_product(exponential, power), geometric)
    b = [factorial(r) * series[r] for r in range(length)]
    c = [(s + 1 + r) * b[r] - (2 * r * n * b[r - 1] if r else 0) for r in range(length)]
    return b, c


def A_and_C(n, s):
    b, c = b_and_c(n, s, s - 1)
    return ([factorial(k + 1) * b[s - 2 - k] for k in range(s - 1)],
            [factorial(k) * c[s - 2 - k] for k in range(s - 1)])


def xi_and_eta(others, A, C):
    e = elementary(others)
    e += [Q(0)] * (len(A) - len(e))
    return sum(a * y for a, y in zip(A, e)), sum(c * y for c, y in zip(C, e))


def I_and_O(n, s):
    """Formula (3.4) and O = (s-1) n^2 A_0."""
    A, C = A_and_C(n, s)
    C1 = C[1] if s > 2 else 0
    return n * (Q(n - 1, 2) * A[0] + C[0] - (s - 2) * C1) - (s - 1) * C[0], (s - 1) * n * n * A[0]
