"""Checks Conjectures 5.7 and 5.8, with the case of equality, for all connected labelled graphs with at most 7 vertices,
using only the definition of F_s. F_s(G) is the number of acyclic subsets of the edge set with s components; it is computed
for all edge sets at once by summing over subsets. Integers only."""
import itertools

import numpy as np


def forests(n):
    """edge mask -> number of components, for all forests of K_n; the edges are numbered"""
    edges = list(itertools.combinations(range(n), 2))
    layer = {0: tuple(range(n))}
    result = {0: n}
    while layer:
        following = {}
        for mask, label in layer.items():
            for i, (u, v) in enumerate(edges):
                if label[u] != label[v] and mask | 1 << i not in following:
                    a, b = label[u], label[v]
                    following[mask | 1 << i] = tuple(a if y == b else y for y in label)
        result.update((mask, len(set(label))) for mask, label in following.items())
        layer = following
    return edges, result


def sum_over_subsets(table, bits):
    for i in range(bits):
        view = table.reshape(-1, 2, 1 << i)
        view[:, 1, :] += view[:, 0, :]


if __name__ == "__main__":
    for n in range(2, 8):
        edges, result = forests(n)
        full = (1 << len(edges)) - 1
        F = np.zeros((n + 1, full + 1), dtype=np.int64)
        for mask, s in result.items():
            F[s, mask] = 1
        for s in range(1, n + 1):
            sum_over_subsets(F[s], len(edges))
        K = [int(F[s, full]) for s in range(n + 1)]
        assert K[1] == n ** (n - 2)
        connected = np.nonzero(F[1] > 0)[0]
        for s in range(2, n + 1):
            for base in {s - 1, 1}:
                difference = (F[s] * K[base] - F[base] * K[s])[connected]
                assert difference.min() == 0 and list(connected[difference == 0]) == [full]
        assert (F[2] * K[1] - F[1] * (K[2] + 1))[connected].min() < 0
        if n == 4:
            cycle = sum(1 << edges.index(e) for e in [(0, 1), (1, 2), (2, 3), (0, 3)])
            assert [int(F[s, cycle]) for s in range(1, 5)] == [4, 6, 4, 1] and K[1:] == [16, 15, 6, 1]
        print("  n = %d: %d connected graphs, equality only for K_n; control (count of K_n plus 1) fails" % (n, len(connected)))
