#!/usr/bin/env python3
"""Construct witnesses for the proposed Spiro upper bound. Python 3, standard library.
For a tree with vertices 0,...,n-1, witness(graph) takes its adjacency list and
returns (case, cost, edge signs), with sorted endpoint tuples as dictionary keys.
Designed for small test instances. Enumerates the support in the random case.
"""
from check_signing import require, distribution, rooted_trees, index_tree
from collections import Counter
import sys
import random


def key(u, v):
    return (min(u, v), max(u, v))


def cost(g, signs):
    total = 0
    for start in range(len(g)):
        stack = [(start, -1, 0)]
        while stack:
            u, parent, path = stack.pop()
            if u > start:
                total += abs(path)
            for v in g[u]:
                if v != parent:
                    s = signs[key(u, v)]
                    require(s in (-1, 1))
                    stack.append((v, u, path + s))
    return total


def component(g, root, excluded):
    # Adapt the component to the preorder representation of check_signing.
    labels = []
    def make(v, parent):
        labels.append(v)
        return tuple(make(w, v) for w in g[v] if w != parent)
    c, odd, desc = index_tree(make(root, excluded))
    return labels, c, odd, desc


def options(data, n):
    labels, children, odd, desc = data
    target = sum(odd) - n // 3  # nearest integer to y - (n-1)/3
    for prob, P in distribution(children, odd, desc, target):
        require(prob > 0)
        yield {key(labels[v], labels[w]): P[w] - P[v]
               for v, row in enumerate(children) for w in row}


def balanced_indices(weights):
    # Pick a subset with sum as close to half as possible.
    subsets = {0: ()}
    for i, amount in enumerate(weights):
        for s, ids in list(subsets.items()):
            subsets.setdefault(s + amount, ids + (i,))
    total = sum(weights)
    return set(subsets[min(subsets, key=lambda s: abs(total - 2*s))])


def witness(g):
    n = len(g)
    require(n >= 5)
    color = [0]*n
    # Count vertices of either color on the v side of each directed edge uv.
    parts = {}
    def count(u, parent):
        c = [0, 0]
        c[color[u]] = 1
        for v in g[u]:
            if v != parent:
                color[v] = 1-color[u]
                a, b = parts[u, v] = count(v, u)
                c[0] += a
                c[1] += b
        return tuple(c)
    sizes = count(0, -1)
    for (u, v), (a, b) in list(parts.items()):
        parts[v, u] = sizes[0]-a, sizes[1]-b

    def branch(u, v, sign, signs):
        signs[key(u, v)] = sign
        for w in g[v]:
            if w != u:
                branch(v, w, -sign, signs)

    def from_root(root, label):
        weights = [parts[root, w][1-color[root]] for w in g[root]]
        selected = balanced_indices(weights)
        signs = {}
        for i, w in enumerate(g[root]):
            branch(root, w, 1 if i in selected else -1, signs)
        return label, cost(g, signs), signs

    for u, v in parts:
        if u < v and 3*min(parts[v,u][color[v]], parts[u,v][color[u]]) >= n-1:
            left = component(g, u, v)
            right = component(g, v, u)
            best = None
            for L in options(left, n):
                for R in options(right, n):
                    signs = {**L, **R, (u,v): 1}
                    W = cost(g, signs)
                    if best is None or W < best[1]:
                        best = 'cut', W, signs
            return best

    major = int(sizes[1] > sizes[0])
    if 3*sizes[major] > 2*(n-1):
        root = next(u for u in range(n)
                    if all(2*parts[u,v][major] <= sizes[major] for v in g[u]))
        return from_root(root, 'majority_same' if color[root] == major else 'majority_other')
    arrow = {}
    for u in range(n):
        big = [v for v in g[u] if 3*max(parts[u,v]) > n-1]
        if not big:
            return from_root(u, 'small_branches')
        arrow[u] = big[0]
    u, v = next((u,v) for u,v in arrow.items() if arrow[v] == u)
    signs = {key(u,v): 1}
    for a, b in [(u,v), (v,u)]:
        for w in g[a]:
            if w != b:
                branch(a, w, -1, signs)
    return 'opposed_arrows', cost(g, signs), signs


def validate(g):
    n = len(g)
    label, W, signs = witness(g)
    M = (7*n*n - 20*n + 24)//12
    core = [i for i, neighbors in enumerate(g) if len(neighbors) >= 2]
    balanced = (len(core) == 2 and core[0] in g[core[1]]
                and abs(len(g[core[0]])-len(g[core[1]])) <= 1)
    require(W <= M and len(signs) == n-1, g, label, W, M)
    if n >= 8:
        require((W == M) == balanced, g, label, W, M)
    return label


def adjacency(children):
    g = [[] for _ in children]
    for i, row in enumerate(children):
        for j in row:
            g[i].append(j)
            g[j].append(i)
    return g


def canonical(g):
    # Use the least centered encoding of a free tree.
    alive = set(range(len(g)))
    while len(alive) > 2:
        leaves = [v for v in alive if len(alive.intersection(g[v])) == 1]
        alive.difference_update(leaves)
    def code(v, p):
        return '(' + ''.join(sorted(code(w, v) for w in g[v] if w != p)) + ')'
    return min(code(v, -1) for v in alive)


if __name__ == '__main__':
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 14
    counts = Counter()
    for n, catalog in rooted_trees(limit):
        if n < 5:
            continue
        seen = set()
        for tree in catalog:
            g = adjacency(index_tree(tree)[0])
            shape = canonical(g)
            if shape not in seen:
                seen.add(shape)
                counts[validate(g)] += 1
        print(n, len(seen), flush=True)
    print('All shapes:', sum(counts.values()), dict(counts))
    rng = random.Random(6415)
    stress = Counter()
    for n in (20, 29, 30, 50, 75, 100):
        for i in range(100):
            children = [[] for _ in range(n)]
            # Mix diffuse trees with those attached to a small branching core.
            cap = rng.choice([2, 3, 5, 10, n])
            for j in range(1, n):
                children[rng.randrange(min(j, cap))].append(j)
            stress[validate(adjacency(children))] += 1
    print('Seeded examples:', sum(stress.values()), dict(stress))
    print('PASS')
