#!/usr/bin/env python3
"""Exact finite audit of the signing lemma in §§1–2 of Spiro_signed_trees.tex.

Run with Python 3.9+ using only the standard library
    python3 recursive.py > recursive.txt

A rooted tree is a tuple of its child trees in the order used for filling.
The parity argument always refers to the original depth. Two implementations
are compared on small trees. The first integrates over all random choices by
dynamic programming. The second explicitly generates each positive-probability
outcome, assigns signs to edges, and walks the undirected paths.

No target or cost bound is substituted for a computed expectation. The code
raises an error on a failed check even if Python is running with -O.
"""
import sys
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from typing import NamedTuple

sys.setrecursionlimit(max(5000, sys.getrecursionlimit()))
cache = lru_cache(maxsize=None)
stats = Counter()


class Law(NamedTuple):
    """Expected counts and costs, with even vertices listed in preorder."""
    positives: object
    odd_pairs: object
    even_pairs: object
    mixed: object
    exceptions: tuple


def require(ok, *detail):
    if not ok:
        raise ArithmeticError(detail)


@cache
def profile(tree, odd):
    children = [profile(c, 1 - odd) for c in tree]
    return (odd + sum(t for t, e in children),
            1 - odd + sum(e for t, e in children))


def average(events):
    """An event is (probability, summary), with exact rational probability."""
    require(sum(p for p, _ in events) == 1, "probability mass")
    if len(events) == 1:
        return events[0][1]
    fields = [sum(p * r[i] for p, r in events) for i in range(4)]
    length = len(events[0][1].exceptions)
    require(all(len(r.exceptions) == length for p, r in events), "even list")
    return Law(*fields, tuple(sum(p * r.exceptions[i] for p, r in events)
                              for i in range(length)))


def join(tree, odd, s, children):
    """Compute actual costs from endpoint bins, conditional on the root value s.

    The root is one part and each child is another. For distinct parts the
    expectation of a product of bin counts factors, since at most one part
    has any randomness left once the root value is fixed. Internal costs
    have already been charged in each child.
    """
    require(abs(s) == odd and len(tree) == len(children), "bad parts")
    hist = [0, 0, 0]  # potential -1, 0, +1
    hist[s + 1] = 1
    bins = []
    oo = ee = mixed = 0
    for child, result in zip(tree, children):
        t, e = profile(child, 1 - odd)
        row = (t - result.positives, e, result.positives)
        bins.append(row)
        oo += result.odd_pairs
        ee += result.even_pairs
        mixed += result.mixed
        for i, a in enumerate(hist, -1):
            if a:
                for j, b in enumerate(row, -1):
                    if b:
                        cost = a * b * abs(i + j - 2 * s)
                        if i and j:
                            oo += cost
                        elif i or j:
                            mixed += cost
                        else:
                            ee += cost
        hist = [a + b for a, b in zip(hist, row)]
    exc = [] if odd else [0]
    for result, row in zip(children, bins):
        extra = sum(hist[j + 1] - row[j + 1] for j in (-1, 1)
                    if abs(j - 2 * s) == 3)
        exc.extend(v + extra for v in result.exceptions)
    return Law(hist[2], oo, ee, mixed, tuple(exc))


def check(tree, odd, d, result, *, given=None, split=None):
    """Condition only at the current odd root, with d its original target."""
    t, e = profile(tree, odd)
    k = (t + d) // 2
    m = (t - abs(d)) // 2
    B = (t * t + d * d) // 2 - t
    positive, oo, ee, mixed, exc = result
    expected_sum = d if given is None else given
    require(2 * positive - t == expected_sum, "mean", result, expected_sum)
    require(oo <= B, "odd pairs", oo, B)
    require(ee <= e * (e - 1), "even pairs", ee)
    require(len(exc) == e and all(0 <= v <= m for v in exc),
            "per-vertex exceptions", exc, m)
    require(mixed == e * t + 2 * sum(exc), "mixed", mixed, exc)
    if not odd:
        x = e - 1
        bound = x * (x - 1) + (x + 1) * t + 2 * x * min(k, t - k) + B
        require(exc[0] == 0, "even root exception")
        require(ee <= x * (x - 1), "even pairs excluding root")
        require(oo + ee + mixed <= bound, "(1)", result, bound)
    if split is not None:
        j, h, D = split
        a = sum(profile(c, 0)[1] for c in tree[:j])
        b = a + profile(tree[j], 0)[1]
        cap = (h - D) // 2
        require(all(v <= cap for v in exc[a:b]), "inside split", exc, cap)
        require(all(v == cap for v in exc[:a] + exc[b:]), "outside split", exc, cap)
        stats["outside_positive"] += (cap > 0) * (e - b + a)
    stats["conditional_vertices" if given is not None else "vertices"] += e


@cache
def solve(tree, odd, d):
    """Return an unconditional law and the possible root-value events."""
    t, e = profile(tree, odd)
    require(abs(d) <= t and (d - t) % 2 == 0, "target", tree, odd, d)
    size = [profile(c, 1 - odd)[0] for c in tree]
    events = {}

    def combine(s, targets):
        require(sum(abs(v) != n for v, n in zip(targets, size)) <= 1,
                "multiple nonconstant children")
        kids = [solve(c, 1 - odd, v)[0] for c, v in zip(tree, targets)]
        return join(tree, odd, s, kids)

    if abs(d) == t:
        sign = 1 if d >= 0 else -1
        events[odd * sign] = (1, combine(odd * sign, [sign * n for n in size]))
    elif not odd:
        left = (t + d) // 2
        targets = []
        for n in size:
            take = min(left, n)
            targets.append(2 * take - n)
            left -= take
        require(left == 0 and sum(targets) == d, "fill")
        events[0] = (1, combine(0, targets))
    else:
        h = max(size)
        j, S = size.index(h), t - h
        if h < S:
            require(t >= 2, "nonconstant small case")
            amplitude = t
            split = None
            stats["small"] += 1
        else:
            D = max(S + t % 2, abs(d) - S)
            require(S <= D <= h and (h - D) % 2 == 0 and D - S <= abs(d)
                    and S + D >= abs(d), "infeasible split", h, S, d, D)
            amplitude = S + D
            split = j, h, D
            stats["split"] += 1
            stats["forced"] += abs(d) == amplitude
        for s in (-1, 1):
            p = Q(amplitude + s * d, 2 * amplitude)
            if p == 0:
                continue
            require(0 < p <= 1, "probability", p)
            targets = [s * n for n in size]
            if split:
                targets[j] = s * D
            r = combine(s, targets)
            check(tree, odd, d, r, given=s * amplitude, split=split)
            if not split:
                require(not any(r.exceptions), "common sign exceptions")
            stats["events"] += 1
            events[s] = p, r
    result = average(list(events.values()))
    check(tree, odd, d, result)
    stats["odd" if odd else "even"] += 1
    return result, events


# Independent enumeration. Construct full vertex potentials in preorder.
# Here k is the target positive count. The smallest feasible D is found
# by a search over parity-compatible child sums, independent of formula (2).
def enumerate_potentials(tree, odd, k):
    t = profile(tree, odd)[0]
    if k == 0 or k == t:
        sign = 1 if k else -1
        yield 1, tuple(sign * b for b in parities(tree, odd))
        return
    sizes = [profile(c, 1 - odd)[0] for c in tree]
    if not odd:
        totals = [sum(sizes[:i]) for i in range(len(tree))]
        options = [enumerate_potentials(c, 1, max(0, min(n, k - a)))
                   for a, c, n in zip(totals, tree, sizes)]
        for choice in product(*options):
            p, values = 1, (0,)
            for weight, part in choice:
                p *= weight
                values += part
            yield p, values
        return
    j = max(range(len(tree)), key=sizes.__getitem__)
    h, d = sizes[j], 2 * k - t
    if 2 * h < t:
        for sign, count in ((1, k), (-1, t - k)):
            yield Q(count, t), tuple(sign * b for b in parities(tree, 1))
        return
    S = t - h
    D = next(a for a in range(h % 2, h + 1, 2) if a >= S and a + S >= abs(d))
    prefix = (1,) + sum((parities(c, 0) for c in tree[:j]), ())
    suffix = sum((parities(c, 0) for c in tree[j + 1:]), ())
    for sign in (-1, 1):
        p = (1 + sign * Q(d, S + D)) / 2
        if p:
            left = tuple(sign * b for b in prefix)
            right = tuple(sign * b for b in suffix)
            for q, middle in enumerate_potentials(tree[j], 0, (h + sign * D) // 2):
                yield p * q, left + middle + right


@cache
def parities(tree, odd):
    return (odd,) + sum((parities(c, 1 - odd) for c in tree), ())


def parent_array(tree):
    parents = []

    def visit(node, parent):
        u = len(parents)
        parents.append(parent)
        for child in node:
            visit(child, u)
    visit(tree, -1)
    return parents


def walk(parents, parity, P):
    require(tuple(map(abs, P)) == parity, "vertex potentials", P)
    adj = [[] for _ in parents]
    for u, v in enumerate(parents):
        if v >= 0:
            sign = P[u] - P[v]
            require(abs(sign) == 1, "edge sign")
            adj[u].append((v, sign))
            adj[v].append((u, sign))
    oo = ee = mixed = pairs = 0
    exc = [0] * len(P)
    for u in range(len(P)):
        stack = [(u, -1, 0)]
        while stack:
            v, prev, total = stack.pop()
            if not u:
                require(total + P[0] == P[v], "root path")
            if u < v:
                w = abs(total)
                pairs += 1
                if P[u] and P[v]:
                    oo += w
                elif P[u] or P[v]:
                    require(w in (1, 3), "mixed path")
                    mixed += w
                    exc[v if P[u] else u] += w == 3
                else:
                    require(w in (0, 2), "even path")
                    ee += w
            for nxt, sign in adj[v]:
                if nxt != prev:
                    stack.append((nxt, v, total + sign))
    require(2 * pairs == len(P) * (len(P) - 1), "pair count")
    stats["pairs"] += pairs
    return Law(P.count(1), oo, ee, mixed, tuple(x for x, y in zip(exc, P) if not y))


def direct(tree, odd, k, parents, expected, by_sign):
    parity = parities(tree, odd)
    groups = {}
    for p, P in enumerate_potentials(tree, odd, k):
        require(p > 0, "nonpositive event")
        groups.setdefault(P[0], []).append((p, walk(parents, parity, P)))
        stats["outcomes"] += 1
    require(groups.keys() == by_sign.keys(), "root sign support")
    for s, items in groups.items():
        mass, law = by_sign[s]
        require(mass == sum(p for p, _ in items), "conditional mass")
        require(average([(Q(p, mass), v) for p, v in items]) == law, "conditional law")
    require(average(sum(groups.values(), [])) == expected, "overall law")
    stats["direct"] += 1


@cache
def trees(n, ordered):
    """All ordered rooted trees, or one sorted tuple per rooted isomorphism type."""
    def forests(left, start):
        if left == 0:
            yield ()
            return
        for i in range(1, left + 1):
            for child in trees(i, ordered):
                if ordered or child >= start:
                    for rest in forests(left - i, child):
                        yield (child,) + rest
    return tuple(forests(n - 1, ()))


def chain(edges, base=()):
    for _ in range(edges):
        base = (base,)
    return base


def caterpillar(leaves):
    tree = ()
    for i, count in enumerate(reversed(leaves)):
        cluster = ((),) * count
        tree = cluster + (tree,) if i % 2 else (tree,) + cluster
    return tree


def binary(depth, skew=False):
    tree = ()
    for i in range(depth):
        other = () if skew else tree
        tree = (tree, other) if i % 2 else (other, tree)
    return tree


def cases():
    plane = [1, 1, 2, 5, 14, 42, 132, 429, 1430]
    rooted = [1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842]
    for n, count in enumerate(plane, 1):
        require(len(trees(n, True)) == count, "plane count", n)
    for n, count in enumerate(rooted, 1):
        require(len(trees(n, False)) == count, "rooted count", n)
    yield "plane 1-9", (t for n in range(1, 10) for t in trees(n, True)), True
    yield "rooted 10-11", (t for n in (10, 11) for t in trees(n, False)), True
    yield "paths", [chain(d) for d in (31, 32, 63, 64, 127, 128)], False
    spiders = []
    for lengths in ([1] * 64, list(range(1, 16)), [41, 23, 22, 21, 20],
                    [65, 5, 4, 3, 2, 1], [31, 30, 29, 28]):
        legs = [chain(d - 1) for d in lengths]
        spiders.extend((tuple(legs), tuple(reversed(legs)), chain(lengths[0], tuple(legs[1:]))))
    yield "spiders", list(dict.fromkeys(spiders)), False
    yield "caterpillars", [caterpillar(l) for l in
                            ([1] * 64, [2, 0, 3, 1] * 14, [0, 1, 4, 0, 0] * 12,
                             [0] * 47 + [40], [20] + [1] * 42 + [12])], False
    yield "binary", [binary(d) for d in (5, 6, 7)] + [binary(64, True), binary(80, True)], False


def run():
    print("Exact audit of §§1–2. Both root parities and all feasible integer targets.")
    print("Each run tests all k from 0 to t. An odd root represents an internal state.")
    print("The first two rows also enumerate outcomes and walk every undirected path.")
    print()
    print("family         trees   max n    even k     odd k  outcomes     pair checks")
    total = Counter()
    for name, family, brute in cases():
        stats.clear()
        solve.cache_clear()
        profile.cache_clear()
        for tree in family:
            parents = parent_array(tree)
            stats["n"] = max(stats["n"], len(parents))
            stats["trees"] += 1
            for odd in (0, 1):
                t, e = profile(tree, odd)
                require(t + e == len(parents), "profile")
                for k in range(t + 1):
                    try:
                        expected, events = solve(tree, odd, 2 * k - t)
                        if brute:
                            direct(tree, odd, k, parents, expected, events)
                    except Exception as error:
                        raise RuntimeError(f"{name}, tree={tree}, odd={odd}, k={k}") from error
                    stats["requested_odd" if odd else "requested_even"] += 1
        print(f"{name:14}{stats['trees']:6,}{stats['n']:8,}{stats['requested_even']:10,}"
              f"{stats['requested_odd']:10,}{stats['outcomes']:10,}{stats['pairs']:16,}")
        total.update(stats)
    print()
    for key, label in [
        ("requested_even", "Requested even-root targets, including inequality (1)"),
        ("requested_odd", "Requested odd-root targets"),
        ("direct", "Targets cross-checked by full enumeration"),
        ("outcomes", "Positive-probability outcomes walked"),
        ("pairs", "Unordered paths priced by direct walks"),
        ("even", "Even-root states including recursive calls"),
        ("odd", "Odd-root states including recursive calls"),
        ("small", "Interior odd-root states with h < S"),
        ("split", "Interior odd-root states with h >= S"),
        ("forced", "Splits with a forced sign"),
        ("events", "Positive-mass conditional checks at interior odd roots"),
        ("vertices", "Unconditional per-even-vertex checks"),
        ("conditional_vertices", "Conditional per-even-vertex checks"),
        ("outside_positive", "Outside vertices with positive conditional exception count")]:
        print(f"{total[key]:12,}  {label}")
    print()
    print("States are memoized within each family. Counts across families may overlap.")
    print("PASS. All exact equalities and bounds held in these finite tests.")


if __name__ == "__main__":
    run()
