"""Checks the normalized matching property (Conjecture 5.10) for n <= 7 from its definition, without the weights of the
paper, by an integral maximum flow. Control from Bencs and Csikvari: the graph of five triangles with a common edge fails it."""
import itertools
from math import gcd

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow


def levels(n, edges):
    """the forests with 0, 1, 2, ... edges"""
    current = {frozenset(): tuple(range(n))}
    result = []
    while current:
        result.append(list(current))
        following = {}
        for forest, label in current.items():
            for e in edges:
                a, b = label[e[0]], label[e[1]]
                if a != b:
                    following.setdefault(forest | {e}, tuple(a if y == b else y for y in label))
        current = following
    return result


def normalized_matching(lower, upper):
    g = gcd(len(lower), len(upper))
    index = {forest: i for i, forest in enumerate(lower)}
    source, sink = len(lower) + len(upper), len(lower) + len(upper) + 1
    total = len(lower) * len(upper) // g
    arcs = [(source, i, len(upper) // g) for i in range(len(lower))]
    for j, forest in enumerate(upper):
        arcs.append((len(lower) + j, sink, len(lower) // g))
        arcs += [(index[forest - {e}], len(lower) + j, total) for e in forest]
    row, column, capacity = np.array(arcs).T
    network = csr_matrix((capacity.astype(np.int32), (row, column)), shape=(sink + 1, sink + 1))
    return maximum_flow(network, source, sink).flow_value == total


if __name__ == "__main__":
    for n in range(2, 8):
        level = levels(n, list(itertools.combinations(range(n), 2)))
        assert all(normalized_matching(a, b) for a, b in zip(level, level[1:]))
        print("  K_%d has the property at every level" % n)
    book = [(0, 1)] + [(i, j) for j in range(2, 7) for i in (0, 1)]
    level = levels(7, book)
    assert not all(normalized_matching(a, b) for a, b in zip(level, level[1:]))
    print("  control: five triangles with a common edge fail it")
