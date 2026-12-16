#!/usr/bin/env python3
"""Reproduce and extend the routing audit for sections 3–6.

Run python3 cases.py (standard library only). No input files. Each vertex
of each free tree counts as a root choice, including symmetric vertices.
Sizes and costs are exact. F12 means 12F, with similar names for bounds.
This finite check says nothing about orders above 15.
"""
from collections import Counter
from fractions import Fraction


def check(ok, *details):
    if not ok:
        raise AssertionError(details)


def canonical(g):
    # Center(s) by simultaneous leaf removal. Two rooted trees are
    # isomorphic exactly when their multisets of child codes agree.
    live = set(range(len(g)))
    while len(live) > 2:
        leaves = [i for i in live if sum(j in live for j in g[i]) == 1]
        live.difference_update(leaves)

    def code(i, parent):
        return tuple(sorted(code(j, i) for j in g[i] if j != parent))
    return min(code(i, -1) for i in live)


def free_trees(limit):
    # Any tree is obtainable by appending a leaf to a smaller tree.
    # Deduplicate after every order, independently of the draft's generator.
    level = [((),)]
    for n in range(2, limit + 1):
        nxt = {}
        for g in level:
            for i in range(n - 1):
                h = list(g)
                h[i] += (n - 1,)
                h.append((i,))
                nxt.setdefault(canonical(h), tuple(h))
        level = nxt.values()
        yield n, level


def distances(g, root):
    d = [-1] * len(g)
    d[root] = 0
    q = [root]
    for i in q:
        for j in g[i]:
            if d[j] < 0:
                d[j] = 1 + d[i]
                q.append(j)
    return d


def alternating(g, roots, plus):
    """Construct real edge signs and traverse all paths, without an LCA rule.

    A pair of roots gets a positive central edge, with negative first signs
    elsewhere. For one root, plus lists neighbors with positive first signs.
    """
    signed = [[] for _ in g]

    def add(i, j, s):
        signed[i].append((j, s))
        signed[j].append((i, s))

    def branch(i, j, s):
        add(i, j, s)
        for k in g[j]:
            if k != i:
                branch(j, k, -s)
    if len(roots) == 2:
        add(roots[0], roots[1], 1)
    for i in roots:
        for j in g[i]:
            if j not in roots:
                branch(i, j, 1 if j in plus else -1)

    paths = [[0] * len(g) for _ in g]
    W = 0
    for start, row in enumerate(paths):
        q = [(start, -1, 0)]
        for i, parent, path in q:
            row[i] = abs(path)
            if i > start:
                W += abs(path)
            for j, s in signed[i]:
                if j != parent:
                    q.append((j, i, path + s))
        check(len(q) == len(g))
    return W, paths


def group(weights):
    """Take a largest branch if it reaches 1/3, else accumulate in
    nonincreasing order. If it exceeds 2/3, the same choice isolates it.
    """
    selected, s = set(), 0
    total = sum(weights.values())
    for j in sorted(weights, key=weights.get, reverse=True):
        selected.add(j)
        s += weights[j]
        if 3*s >= total:
            return selected, s
    raise AssertionError("empty weights")


def medians(g, c, dist, part, a, b, F12, goal12, stats):
    n = len(g)
    # c=0 is the larger class A. Evaluate the distance objective at
    # every vertex before testing the branch characterization.
    objective = [sum(row[i] for i in range(n) if c[i] == 0) for row in dist]
    low = min(objective)
    check(3*b <= n+1 and a >= (5 if n >= 8 else 3))
    if objective.count(low) > 1:
        stats['multiple_median_trees'] += 1
    for i in range(n):
        weights = {j: part[i, j][0] for j in g[i]}
        for j, w in weights.items():
            check(objective[j] - objective[i] == a - 2*w, g, i, j)
            stats['gradient_tests'] += 1
        check((objective[i] == low) == (2*max(weights.values()) <= a), g, i)
        if objective[i] != low:
            continue
        if b == 1:
            check(c[i] == 1 and len(g[i]) == n-1)
            W, _ = alternating(g, (i,), set(g[i][:a//2]))
            check(W == ((n-1)**2+1)//2 and 12*W <= goal12)
            if n < 8:
                check(W == F12//12)
            else:
                check(F12-12*W >= (n-2)*(n-6) >= 12)
            stats['stars'] += 1
        elif c[i] == 0:
            stats['root_A'] += 1
            W, _ = alternating(g, (i,), set(g[i]))
            local = a*b + sum(w*(w-1) for w in weights.values()) + b*(b-1)
            bound = n*b + a*(a-1)//2 - n + 1 - (a-1)//2
            check(W <= local <= bound and 12*bound <= goal12, g, i)
        else:
            check(sum(weights.values()) == a and min(weights.values()) >= 1)
            nonsingle = max(weights.values()) >= 2
            if nonsingle:
                plus, s = group(weights)
                stats['root_B_deep'] += 1
            else:
                s = a//2
                plus = set(g[i][:s])
                stats['root_B_single'] += 1
            check(a <= 3*s <= 2*a and sum(weights[j] for j in plus) == s)
            W, paths = alternating(g, (i,), plus)
            local = a*b + (b-1)*(b-2) + s*s + (a-s)**2 - a
            coarse9 = 9*(n*b-n-2*b+2) + 5*a*a
            check(W <= local and 9*local <= coarse9 and 12*coarse9 <= 9*F12)
            if nonsingle:
                # Each branch's first A vertex pairs for free with every
                # other A vertex there. The local bound charged 2 to each.
                pairs = [(j, v) for j in g[i] for v in range(n)
                         if v != j and c[v] == 0 and dist[j][v] < dist[i][v]]
                check(len(pairs) == sum(w-1 for w in weights.values()) >= 1)
                check(all(paths[j][v] == 0 for j, v in pairs))
                stats['free_pairs'] += len(pairs)
                check(W <= local - 2*len(pairs) and 12*(local-2) <= goal12)
            else:
                saving9 = coarse9 - 9*local
                check(2*saving9 >= a*a-9 and 12*local <= goal12)
                if n >= 8:
                    if a >= 6:
                        check(saving9 >= 9)
                        stats['single_a6plus'] += 1
                    else:
                        check((a, b, n) == (5, 3, 8) and W <= local <= 25)
                        stats['single_a5'] += 1
            check(12*W <= goal12, g, i, W)


def opposite(g, c, part, a, b, i, j, F12, goal12, stats):
    n = len(g)
    k, ell = divmod(n-1, 3)
    x = part[j, i][c[i]] - 1
    z = part[i, j][c[j]] - 1
    y, w = part[j, i][c[j]], part[i, j][c[i]]
    check(3*min(x+1, z+1) > n-1 and x+y+z+w == n-2)
    squares = 0
    for root, other, total in ((i, j, x), (j, i, z)):
        counts = []
        for h in g[root]:
            if h != other:
                counts.append(part[root, h][c[root]])
                # Away from that branch, the far side of the central edge
                # supplies > r vertices odd from this endpoint.
                check(3*part[h, root][c[other]] > n-1)
                check(counts[-1] <= k, g, root, other, h, counts[-1])
                stats['branch_caps'] += 1
        sq = sum(t*t for t in counts)
        check(sum(counts) == total >= k and sq <= k*k + (total-k)**2)
        squares += sq
    W, paths = alternating(g, (i, j), set())
    # Recover sides by deleting the center edge independently of the signs.
    side = [i]
    for v in side:
        side.extend(t for t in g[v] if t != j and t not in side)
    check(len(side) == x+1+y)
    for p in side:
        for q in range(n):
            if q not in side:
                check(paths[p][q] == int(c[p] != c[q]))
    local = a*b - (n-2) + squares + y*y + w*w
    cap4 = n*n + 4*(-(n-2)+2*k*k+(n-2-2*k)**2)
    check(W <= local and 4*local <= cap4 and 3*cap4 <= goal12)
    check(F12-3*cap4 == 24*k - (16 if ell == 0 else 0))
    stats['arrow_edges'] += 1


def small_root(g, c, part, i, route, F12, goal12, stats, errors):
    n = len(g)
    x = {j: part[i, j][c[i]] for j in g[i]}
    y = {j: part[i, j][1-c[i]] for j in g[i]}
    u, v = sum(x.values()), sum(y.values())
    positive = [j for j in g[i] if x[j]]
    check(3*max(max(x.values()), max(y.values())) <= n-1)
    if 3*u == n-1 and len(positive) == 1:
        # Complete the exceptional branch to exactly r with single leaves.
        h = positive[0]
        leaves = [j for j in g[i] if j != h]
        check(all(y[j] == 1 for j in leaves) and y[h] <= u)
        # This case cannot survive Section 3: the two odd counts at
        # edge i-h are x[h] = r and v-y[h] >= r. Test the fallback anyway.
        check(route == 'cut' and x[h] == u <= v-y[h])
        check(part[h, i][c[h]] == v-y[h])
        plus = {h, *leaves[:u-y[h]]}
        check(2*sum(y[j] for j in plus) == v)
        variant = 'exact_split'
    else:
        plus, s = group(y)
        if 3*max(y.values()) > 2*v:
            check(s == max(y.values()))
        else:
            check(v <= 3*s <= 2*v)
        variant = 'u_equal_multi' if 3*u == n-1 else 'u_above'
    D = abs(sum(w if j in plus else -w for j, w in y.items()))
    sq = sum(t*t for t in x.values())
    check((v*v+D*D) % 2 == 0)
    bound = (u+1)*v + sq - u + (v*v+D*D)//2 - v
    W, _ = alternating(g, (i,), plus)
    check(W <= bound, g, i, W, bound)
    if variant == 'exact_split':
        check(D == 0 and 12*bound <= goal12)
        stats['excluded_exact_split'] += 1
    stats['quiet_'+route] += 1
    if 12*bound > goal12:
        errors[n, route, u, v, D, bound] += 1
        stats['unguarded_fail'] += 1
        check(route == 'large' and 3*max(u+1, v) > 2*(n-1))
    if route != 'small':
        return
    stats[variant] += 1
    check(n-1 <= 3*u <= 2*(n-1)-3 and u+v == n-1)
    check(3*D <= max(3*u-(n-1), v))
    check(12*bound <= goal12)
    # In (4), use the computed upper bound in place of W. Also test
    # the full numerical D allowance, independent of branch ordering.
    check(2*bound-n*(n-1)+n == 2*sq-(u+1)**2+D*D+2)
    cap3 = 0 if variant == 'exact_split' else max(3*u-(n-1), v)
    check(9*12*bound + 6*(cap3*cap3-9*D*D) <= 9*goal12)
    if 3*u > n-1:
        check(9*sq <= (n-1)**2+(3*u-(n-1))**2)
    elif len(positive) > 1:
        check(sq <= (u-1)**2 + 1)


def audit(g, stats, errors):
    n = len(g)
    F12 = 7*n*n-20*n+24
    goal12 = F12 - (12 if n >= 8 else 0)
    dist = [distances(g, i) for i in range(n)]
    c = [d % 2 for d in dist[0]]
    if 2*sum(c) > n:
        c = [1-t for t in c]
    a, b = n-sum(c), sum(c)
    edges = [(i, j) for i in range(n) for j in g[i] if i < j]
    part = {}
    for i in range(n):
        for j in g[i]:
            # v is in the j branch at i iff j is closer to v.
            side = [c[v] for v in range(n) if dist[j][v] < dist[i][v]]
            part[i, j] = (side.count(0), side.count(1))
    cut = any(3*min(part[j, i][c[j]], part[i, j][c[i]]) >= n-1
              for i, j in edges)
    big = {(i, j) for (i, j), sizes in part.items() if 3*max(sizes) > n-1}
    quiet = [i for i in range(n) if all((i, j) not in big for j in g[i])]
    if cut:
        route = 'cut'
    elif 3*a > 2*(n-1):
        route = 'large'
        medians(g, c, dist, part, a, b, F12, goal12, stats)
    else:
        arrows = [(i, j) for i, j in edges if (i, j) in big and (j, i) in big]
        check(bool(quiet) != bool(arrows), g)
        route = 'small' if quiet else 'arrow'
        if len(arrows) > 1:
            stats['multiple_arrow_trees'] += 1
        for i, j in arrows:
            opposite(g, c, part, a, b, i, j, F12, goal12, stats)
    stats[route] += 1
    for i in quiet:
        small_root(g, c, part, i, route, F12, goal12, stats, errors)


def main():
    all_stats, errors = Counter(), Counter()
    fields = ('cut', 'large', 'arrow', 'small')
    known = (3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159, 7741)
    print("Each tree counts once. Roots count vertices, including symmetric ones.")
    print("Orders 5–15. Goal = F for n < 8 and F - 1 for n >= 8.")
    print("n  trees  cut  large  arrow  small  eligible_roots  unguarded_failures")
    for n, trees in free_trees(15):
        if n < 5:
            continue
        st = Counter()
        for g in trees:
            audit(g, st, errors)
        check(len(trees) == sum(st[key] for key in fields) == known[n-5])
        print(n, len(trees), *(st[k] for k in fields),
              st['quiet_small'], st['unguarded_fail'], sep='  ', flush=True)
        all_stats.update(st)
        if n == 14:
            row = tuple(all_stats[k] for k in fields)
            check(row == (308, 1422, 106, 3606), row)
            print("5–14 totals", sum(row), *row, all_stats['quiet_small'],
                  all_stats['unguarded_fail'], sep='  ')
    s = all_stats
    row = tuple(s[k] for k in fields)
    print("5–15 totals", sum(row), *row, s['quiet_small'], s['unguarded_fail'], sep='  ')
    check(s['quiet_small'] == 13365 and s['unguarded_fail'] == 46)
    check(s['large'] + s['multiple_median_trees'] <=
          s['stars'] + s['root_A'] + s['root_B_deep'] + s['root_B_single'])
    print("\nSection 4. All distance minimizers, excluding prior cuts")
    print("Neighbor distance-difference checks", s['gradient_tests'])
    print("Trees with multiple minimizers", s['multiple_median_trees'])
    print("Star centers", s['stars'])
    print("Nonstar medians in A", s['root_A'])
    print("Nonstar medians in B with a multi-A branch", s['root_B_deep'])
    print("First-to-deeper pairs saving 2 each", s['free_pairs'])
    print("Nonstar medians in B with all A weights 1", s['root_B_single'])
    print("Of these at n >= 8, a >= 6 / a = 5", s['single_a6plus'], s['single_a5'])
    print("\nSections 5–6. Excluding cuts and oversized classes")
    print("All possible opposite-arrow edges", s['arrow_edges'])
    print("Trees with multiple such edges", s['multiple_arrow_trees'])
    print("Individual branch caps", s['branch_caps'])
    print("Eligible roots by u > r / u = r multiple / u = r exact split",
          s['u_above'], s['u_equal_multi'], s['exact_split'])
    check(s['u_above'] + s['u_equal_multi'] == s['quiet_small'])
    print("Eligible failures 0 (actual D and full permitted D bound)")
    print("\nDiagnostic only. Apply the small-branch rule before routing.")
    print("Use a largest branch first, then descending weights until at least v/3.")
    print("Excluded quiet roots in cut / large routes", s['quiet_cut'], s['quiet_large'])
    print("D = 0 special cases checked separately, all in the cut route",
          s['excluded_exact_split'])
    print("Apparent failures using the selected D, all outside Section 6")
    print("n  actual_route  u  v  D  bound  goal  count")
    for (n, route, u, v, D, bound), count in sorted(errors.items()):
        goal = Fraction(7*n*n-20*n+24, 12) - (n >= 8)
        print(n, route, u, v, D, bound, goal, count, sep='  ')
    print("Total", sum(errors.values()))
    print("PASS")


if __name__ == '__main__':
    main()
