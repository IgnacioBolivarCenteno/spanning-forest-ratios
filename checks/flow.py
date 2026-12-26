"""Builds the flow of Theorem 1.1 on all labelled forests of K_n for n <= 7 and checks (S'), (D'), Corollary 2.4, the constant
sums, positivity, the growing random forest of Corollary 1.2(a), and the numbers of Section 5."""
import itertools
from fractions import Fraction as Q
from functools import lru_cache

from weights import A_and_C, I_and_O, kappa_tau_x, xi_and_eta


def components(n, forest):
    label = list(range(n))
    for u, v in forest:
        a, b = label[u], label[v]
        label = [a if y == b else y for y in label]
    blocks = {}
    for v in range(n):
        blocks.setdefault(label[v], []).append(v)
    return [tuple(block) for block in blocks.values()]


def all_forests(n):
    """level[s] = set of the forests of K_n with s components (frozensets of edges)."""
    level = {n: {frozenset()}}
    for s in range(n, 1, -1):
        level[s - 1] = set()
        for forest in level[s]:
            for A, B in itertools.combinations(components(n, forest), 2):
                for u in A:
                    for v in B:
                        level[s - 1].add(forest | {(min(u, v), max(u, v))})
    return level


@lru_cache(None)
def w_root(tree, r):
    """Formula (2.2)."""
    neighbours = {}
    for u, v in tree:
        neighbours.setdefault(u, []).append(v)
        neighbours.setdefault(v, []).append(u)
    branches = []
    for v in neighbours.get(r, []):
        block, stack = {v}, [v]
        while stack:
            for y in neighbours[stack.pop()]:
                if y != r and y not in block:
                    block.add(y)
                    stack.append(y)
        branches.append((v, block))
    sizes = [len(block) for _, block in branches]
    weight = {}
    for i, (v, block) in enumerate(branches):
        kappa, tau, x = kappa_tau_x(sizes[i], sizes[:i] + sizes[i + 1:], sum(sizes))
        weight[min(r, v), max(r, v)] = x
        for e, y in w_root(frozenset(e for e in tree if e[0] in block and e[1] in block), v).items():
            weight[e] = kappa * y + tau
    return weight


@lru_cache(None)
def w_mean(tree, vertices):
    weight = dict.fromkeys(tree, Q(0))
    for r in vertices:
        for e, y in w_root(tree, r).items():
            weight[e] += y / len(vertices)
    return weight


def one_tree(n, level):
    received, received_mean = {}, {}
    for tree in level[1]:
        for r in range(n):
            weight = w_root(tree, r)
            assert min(weight.values()) > 0 and sum(weight.values()) == Q(n * (n - 1), 2)
            for e, y in weight.items():
                received[tree - {e}, r] = received.get((tree - {e}, r), 0) + y
        for e, y in w_mean(tree, tuple(range(n))).items():
            received_mean[tree - {e}] = received_mean.get(tree - {e}, 0) + y
    for (forest, r), y in received.items():
        assert y == next(len(block) for block in components(n, forest) if r in block) ** 2
    for forest, y in received_mean.items():
        a, b = map(len, components(n, forest))
        assert y == a * a - a * b + b * b


def flow(n, s, level, change=0):
    A, C = A_and_C(n, s)
    f = {}
    for psi in level[s - 1]:
        blocks = components(n, psi)
        for i, block in enumerate(blocks):
            xi, eta = xi_and_eta([len(y) for j, y in enumerate(blocks) if j != i], A, C)
            for e, y in w_mean(frozenset(e for e in psi if e[0] in block), block).items():
                f[psi - {e}, psi] = (xi + change) * y + eta
    return f


def sums(f):
    down, up = {}, {}
    for (phi, psi), y in f.items():
        down[psi] = down.get(psi, 0) + y
        up[phi] = up.get(phi, 0) + y
    return down, up


if __name__ == "__main__":
    for n in range(2, 8):
        level = all_forests(n)
        one_tree(n, level)
        for s in range(2, n + 1):
            f = flow(n, s, level)
            assert min(f.values()) > 0
            assert len(f) == (n - s + 1) * len(level[s - 1])
            down, up = sums(f)
            I, O = I_and_O(n, s)
            assert set(down) == level[s - 1] and set(down.values()) == {I}
            assert set(up) == level[s] and set(up.values()) == {O}
            # one step of the growing random forest: uniform on level s gives uniform on level s - 1
            assert all(y / O / len(level[s]) == Q(1, len(level[s - 1])) for y in down.values())
        print("  n = %d: numbers of forests with 1, ..., n components:" % n, [len(level[s]) for s in range(1, n + 1)])
        if n == 4:
            assert [len(level[s]) for s in range(1, 5)] == [16, 15, 6, 1]
            stars = 0
            for tree in level[1]:
                degree = [sum(v in e for e in tree) for v in range(4)]
                stars += max(degree) == 3
                for (u, v), y in w_mean(tree, (0, 1, 2, 3)).items():
                    expected = 2 if max(degree) == 3 else 1 if degree[u] == degree[v] == 2 else Q(5, 2)
                    assert y == expected
            assert stars == 4 and I_and_O(4, 2) == (15, 16)
    assert len(set(sums(flow(5, 3, all_forests(5), change=1))[1].values())) > 1
    print("  control: with xi replaced by xi + 1 the sums are not constant (n = 5, s = 3)")
