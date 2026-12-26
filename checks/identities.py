"""Tests every numbered identity and bound of Sections 2 and 3 of the paper in exact arithmetic: for all integer partitions
up to a given size and for random rational sizes. These statements are proved by hand in the paper."""
import random
from fractions import Fraction as Q
from math import comb, factorial

from weights import (A_and_C, I_and_O, b_and_c, elementary, kappa_tau_x, mean, p_and_q, without, xi_and_eta)

random.seed(1)


def partitions(n, parts=None, largest=None):
    largest = n if largest is None else largest
    if n == 0:
        if parts in (None, 0):
            yield []
        return
    if parts == 0:
        return
    for x in range(min(n, largest), 0, -1):
        for rest in partitions(n - x, None if parts is None else parts - 1, x):
            yield [x] + rest


def random_sizes(total, parts):
    numbers = [Q(random.randint(1, 60)) for _ in range(parts)]
    return [x * total / sum(numbers) for x in numbers]


def lemma_exp(l, M):
    p, q = p_and_q(l, M)
    pq = [p_and_q(without(l, i), M) for i in range(len(l))]
    e = elementary(l)
    derivative = [k * e[k] for k in range(1, len(e))]
    assert mean(derivative, M) == M * (p - 1)
    assert all(x * qi == p - pi for x, (pi, qi) in zip(l, pq))
    assert sum(x * pi for x, (pi, _) in zip(l, pq)) == M * (p - 1)
    assert sum(x * qi for x, (_, qi) in zip(l, pq)) == M * q - p
    assert sum(x * x * qi for x, (_, qi) in zip(l, pq)) == p * sum(l) - M * (p - 1)


def bounds(b, others, M):
    p, q = p_and_q(others, M)
    kappa, tau, x = kappa_tau_x(b, others, M)
    assert kappa > 0 and b * q <= p and M * q >= 2 * p - 1
    assert tau >= Q(1) / (2 * M) and x >= Q(M + 2 - b) / (2 * M) >= Q(1) / M


def identity_S(sizes, M):
    m, total = M + 1, 0
    for i, b in enumerate(sizes):
        others = without(sizes, i)
        kappa, tau, x = kappa_tau_x(b, others, M)
        term = x + kappa * b * (b - 1) / 2 + tau * (b - 1)
        assert term == Q(m) / 2 * b * b * p_and_q(others, M)[1]
        total += term
    assert total == Q(m) * M / 2


def identity_D(sizes, b, shift=0):
    """sizes: branches of A at the root; b: size of B. A shift of x is the control."""
    a = 1 + sum(sizes)
    M, m = a + b - 1, a + b
    p, q = p_and_q(sizes, M)
    x = kappa_tau_x(b, sizes, M)[2] + shift
    kt = [kappa_tau_x(y + b, without(sizes, i), M)[:2] for i, y in enumerate(sizes)]
    sum_kappa = sum(k * y * y for y, (k, _) in zip(sizes, kt))
    sum_tau = sum(t * y * b for y, (_, t) in zip(sizes, kt))
    if not shift:
        assert sum_kappa == m * m - Q(m * m * b) / M * p
        assert sum_tau == -Q(b * (M - b)) / 2 - Q(3 * m * b) / 2 + Q(m * b) / M * (M + b) * p - Q(m * b * b) / 2 * q
        assert b * x == Q(b * (b - 1)) / 2 - Q(m * b) / M * (b - 1) * p + Q(m * b * b) / 2 * q
    return b * x + sum_kappa + sum_tau == a * a


def symmetric_functions(l):
    d, e = len(l), elementary(l) + [Q(0)] * 4
    one = [elementary(without(l, i)) + [Q(0)] * 4 for i in range(d)]
    two = {(i, j): elementary(without(l, i, j)) + [Q(0)] * 4 for j in range(d) for i in range(j)}
    for k in range(d + 1):
        assert sum(l[i] * one[i][k] for i in range(d)) == (k + 1) * e[k + 1]
        assert sum(l[i] ** 2 * one[i][k] for i in range(d)) == e[1] * e[k + 1] - (k + 2) * e[k + 2]
        assert sum(one[i][k] for i in range(d)) == (d - k) * e[k]
        assert sum(l[i] * l[j] * y[k] for (i, j), y in two.items()) == comb(k + 2, 2) * e[k + 2]
        assert (sum((l[i] ** 2 + l[j] ** 2) * y[k] for (i, j), y in two.items())
                == (d - 1 - k) * (e[1] * e[k + 1] - (k + 2) * e[k + 2]))


def coefficients(n, s):
    N, L = n - s + 1, s + 3
    b, c = b_and_c(n, s, L)
    h = [Q(1), Q(n + s - 1)]
    for r in range(1, L - 1):
        h.append((n + s - 1 + r) * h[r] - 2 * r * n * h[r - 1])
    # h is the series of e^{2nt} (1-t)^N, and b is h divided twice by 1 - 2t
    for r in range(L):
        assert h[r] == sum(comb(r, i) * (2 * n) ** (r - i) * (-1) ** i * factorial(i) * comb(N, i) for i in range(r + 1))
        assert b[r] == sum(Q(factorial(r), factorial(r - i)) * (i + 1) * 2 ** i * h[r - i] for i in range(r + 1))
    assert all(h[r] >= n * h[r - 1] > 0 for r in range(1, s + 1))
    g = [(s + 1 + r) * h[r] - (2 * r * n * h[r - 1] if r else 0) for r in range(L)]
    assert all(g[r] >= (s + 1 - r) * h[r] for r in range(s + 1))
    for r in range(L):
        first = sum(Q(factorial(r), factorial(r - i)) * (i + 1) * 2 ** i * g[r - i] for i in range(r + 1))
        second = sum(4 * Q(factorial(r), factorial(r - 1 - i)) * comb(i + 2, 2) * 2 ** i * h[r - 1 - i] for i in range(r))
        assert c[r] == first + second
    assert all(b[r] > 0 and c[r] > 0 for r in range(s + 1))
    assert all(b[r + 1] == (N + r) * b[r] + 2 * c[r] - (2 * r * c[r - 1] if r else 0) for r in range(L - 1))
    for t in (Q(1, 7), Q(-3, 5), Q(5, 3)):
        assert ((1 - t) * (1 - 2 * t) * (2 * n - N / (1 - t) + 4 / (1 - 2 * t))
                == N + 2 * (1 - t) * (s + 1 - 2 * n * t))
    A, C = A_and_C(n, s)
    for k in range(s - 1):
        r = s - 2 - k
        assert comb(k + 2, 2) * C[k] - Q((k + 2) * (2 * s - k - 1), 2) * A[k] + (r * n * A[k + 1] if r else 0) == 0
    for j in range(2, s):
        r = s - 1 - j
        assert Q(n - j, 2) * A[j - 1] - Q(j, 2) * A[j - 2] + j * C[j - 1] - (r * C[j] if r else 0) == 0


def left_I(m, A, C):
    total = 0
    for i, x in enumerate(m):
        xi, eta = xi_and_eta(without(m, i), A, C)
        total += xi * x * (x - 1) / 2 + eta * (x - 1)
    return total


def left_O(a, A, C):
    total = 0
    for j in range(len(a)):
        for i in range(j):
            xi, eta = xi_and_eta(without(a, i, j), A, C)
            total += (a[i] ** 2 - a[i] * a[j] + a[j] ** 2) * xi + a[i] * a[j] * eta
    return total


def forest_counts(n_max):
    """Numbers of forests of K_n with s components, from Cayley's formula (component of the last vertex)."""
    F = {(0, 0): 1}
    for n in range(1, n_max + 1):
        for s in range(1, n + 1):
            F[n, s] = sum(comb(n - 1, k - 1) * (k ** (k - 2) if k > 1 else 1) * F.get((n - k, s - 1), 0)
                          for k in range(1, n + 1))
    return F


if __name__ == "__main__":
    cases = 0
    for M in range(1, 15):
        for sizes in list(partitions(M)) + [random_sizes(M, d) for d in range(1, 6)]:
            lemma_exp(sizes, M)
            identity_S(sizes, M)
            for i, b in enumerate(sizes):
                bounds(b, without(sizes, i), M)
            cases += 1
        for b in range(1, M + 1):
            for sizes in list(partitions(M - b)) + ([random_sizes(M - b, d) for d in range(1, 5)] if b < M else []):
                bounds(b, sizes, M)
                assert identity_D(sizes, b)
                assert not identity_D(sizes, b, shift=Q(1, 1000))
                cases += 1
    print("  Section 2: identities and bounds in", cases, "cases; control (x changed by 1/1000) fails (D) as it should")
    for sizes in list(partitions(9)) + [random_sizes(Q(7, 2), d) for d in range(1, 9)]:
        symmetric_functions(sizes)
    for n in range(2, 26):
        for s in range(2, n + 1):
            coefficients(n, s)
    F = forest_counts(25)
    cases = 0
    for n in range(2, 15):
        for s in range(2, n + 1):
            A, C = A_and_C(n, s)
            I, O = I_and_O(n, s)
            assert I > 0 and O > 0
            assert all(left_I(m, A, C) == I for m in list(partitions(n, s - 1)) + [random_sizes(n, s - 1)])
            assert all(left_O(a, A, C) == O for a in list(partitions(n, s)) + [random_sizes(n, s)])
            cases += 1
    for n in range(2, 26):
        for s in range(2, n + 1):
            I, O = I_and_O(n, s)
            assert I * F[n, s - 1] == O * F[n, s]
        assert I_and_O(n, 2) == (Q((n - 1) * (n + 6), 2), n * n)
    A, C = A_and_C(8, 4)
    assert len({left_I(m, [A[0], A[1] + 1, A[2]], C) for m in partitions(8, 3)}) > 1
    print("  Section 3: coefficients for n <= 25, (I) and (O) for", cases, "pairs (n, s) and all sizes; control (A_1 changed) fails (I)")
    print("  I/O = F_s(K_n)/F_{s-1}(K_n) for n <= 25; for s = 2 it is (n-1)(n+6)/(2n^2)")
