# The signed Wiener index of trees

**A Lean 4 proof of the upper inequality in [Spiro’s Conjecture 6.4](https://arxiv.org/pdf/2106.11869#page=14).** The proof gives the exact maximum for every order $n \ge 5$ and identifies the unique maximizing tree up to isomorphism for $n \ge 8$.

[Read the paper](paper/Spiro_signed_trees_v2.pdf) · [Single-file proof](SpiroStandalone.lean) · [Main results](Spiro/Result.lean) · [Verification log](verification.log) · [Computational checks](validation/README.md)

## The question

Give every edge of a tree a sign, $+1$ or $-1$. For each unordered pair of vertices, add the signs on its unique path, using the same sign in either direction. Take the absolute value and sum over all pairs. Write $W_*(T)$ for the smallest total among all signings.

**Which tree makes that minimum as large as possible?**

A balanced double star does. Join two centers and split the other $n-2$ vertices as evenly as possible between them as leaves. For every $n \ge 5$,

$$
\max_{|V(T)|=n} W_*(T) = \left\lfloor\frac{7n^2-20n+24}{12}\right\rfloor.
$$

At ten vertices the two centers each have four leaves. The best signing gives a total of **43**, compared with **41** for the ordinary star. From eight vertices onward, every maximizing tree is isomorphic to the balanced double star.

The [formal statement](Spiro/Conjecture.lean) also covers orders one through four, where each tree already has a vertex cover of size at most two. This is Spiro’s double-star condition. The separate lower inequality about paths is outside the scope of this project.

## Check the proof

The [single-file proof](SpiroStandalone.lean) needs only Lean **4.24.0** and its standard library. With the pinned toolchain installed, run

```sh
git clone https://github.com/rapture-sudo/spiro-signed-trees.git
cd spiro-signed-trees
lean --trust=0 SpiroStandalone.lean
```

For the modular build and the [axiom audit](Audit.lean), run

```sh
lake build
lake env lean --trust=0 Audit.lean
```

For a full kernel replay, run `bash verify.sh --replay`. The script checks each module against its imports, rejects new project axioms and reports compiler-generated executable copies of recursive functions ending in `._unsafe_rec`. Lean checks their logical definitions and excludes those executable copies from replay. Both checks use the same Lean kernel.

The proof uses no `sorry` placeholders and no custom axioms. The project was developed with AI assistance. Independent review of the definitions and the proof is welcome, especially the correspondence with Spiro’s original statement. We make no claim of priority or peer review.

## Start the review here

| Question | Lean declaration | Source |
| --- | --- | --- |
| What is being minimized? | `Paths.wiener`, `Paths.Wstar_edge_minimum` | [Spiro/Minimum.lean](Spiro/Minimum.lean) |
| Is this Spiro’s ordered sum divided by two? | `Paths.twice_wiener`, `Paths.dist_trail` | [Spiro/Edges.lean](Spiro/Edges.lean) |
| Are vertex lists complete and duplicate-free? | `Paths.vertices_complete`, `Paths.vertices_nodup` | [Spiro/Paths.lean](Spiro/Paths.lean) |
| Is each path a genuine unique trail? | `route_trail`, `Walk.eq_route` | [Spiro/Walks.lean](Spiro/Walks.lean), [Spiro/Trail.lean](Spiro/Trail.lean) |
| Does the tree representation cover finite trees? | `Graph.represent`, `Graph.code_connected`, `Graph.code_acyclic` | [Spiro/Graph.lean](Spiro/Graph.lean), [Spiro/Converse.lean](Spiro/Converse.lean) |
| Can vertex names change the result? | `Isomorphic.Wstar_eq`, `Graph.HasIndex.unique` | [Spiro/Invariance.lean](Spiro/Invariance.lean), [Spiro/Result.lean](Spiro/Result.lean) |
| Does a double star always suffice? | `spiro_upper`, `Graph.spiro_upper` | [Spiro/Conjecture.lean](Spiro/Conjecture.lean), [Spiro/Result.lean](Spiro/Result.lean) |
| What is the exact maximum? | `sharp_maximum`, `balanced_value` | [Spiro/Conjecture.lean](Spiro/Conjecture.lean), [Spiro/Result.lean](Spiro/Result.lean) |
| When is equality possible? | `equality_iff`, `Graph.sharp` | [Spiro/Result.lean](Spiro/Result.lean) |

All names in the table are in the `Spiro` namespace. For arbitrary labels, a graph is a duplicate-free finite list of vertices and a symmetric, irreflexive adjacency relation. Connectivity means every nontrivial partition has a crossing edge. Acyclicity means every edge is a bridge. A tree code is built from one vertex by joining the retained roots of disjoint trees, retaining the left root. The labeling theorems connect the two representations. The graph index is defined by transporting the edge-sign minimum along an adjacency-preserving bijection.

## How the proof differs from the research draft

The [research draft](paper/Spiro_signed_trees_v2.pdf) uses a distribution whose expected positive root-path count is prescribed. The formal argument replaces this step by a deterministic inequality. If the target count is $p$, a signing with actual count $P$ can be chosen for **any** integer coefficient $k$ so that

$$
  W + kP \le B(p)+kp.
$$

Here $B$ is the side budget defined in `Spiro/Support.lean`, with the extra root term for an even top. At a cut the cross cost is affine in either count when the other is fixed. Choose the first signing using the second target. Then choose the second signing using the first actual count. Adding the inequalities controls the full cross term, including the product of the two counts. This proves the bound needed for the theorem. It does not certify every sentence of the draft’s stronger distribution lemma.

* `Even.lean`, `Light.lean`, `HeavyBudget.lean`, `Heavy.lean` and `Rooted.lean` prove the new induction. `Split.lean` includes additional arithmetic for the original formulation.
* `Cross.lean`, `Side.lean` and `Cut.lean` connect the estimates across a qualifying edge and control integer rounding.
* `Alternating.lean`, `Packing.lean`, `Margins.lean`, `GroupBounds.lean`, `Cases.lean`, `Centroid.lean`, `Descent.lean`, `Unequal.lean`, `Center.lean` and `Opposite.lean` handle the remaining cases.
* `Stars.lean` and `Extremal.lean` give exact cost and attainment for the balanced double star. `Main.lean` combines the cases. `Conjecture.lean` also treats orders one through four directly.

The [LaTeX source](paper/Spiro_signed_trees_v2.tex) builds with two runs of pdfLaTeX in the paper directory using a full TeX Live installation. The checks referred to in the draft are available under [validation/](validation/README.md).

## Provenance and trust

The source problem is Sam Spiro, *The Wiener index of signed graphs*, Definition 1 and Conjecture 6.4, [arXiv:2106.11869](https://arxiv.org/abs/2106.11869). The companion draft credits Tyler Satchel Orden for the double-star calculation and prior finite checks in [aiXiv:2612.05118](https://aixiv.online/abs/2612.05118). The formal project derives its own results and uses neither paper as a Lean axiom.

The audit lists the dependencies of central results. The only foundational axioms reported are propositional extensionality, classical choice and quotient soundness, or a subset of these. Numerical evaluations in the audit illustrate examples. They are outside the proof. No claim of independent human review is made.

## Recorded checks

The clean project build, printed theorem types, 30 axiom checks, numerical smoke tests and module-by-module kernel replay are in `verification.log`. The standalone compilation and kernel replay are in `standalone.log`. To repeat this second replay from the project directory in a POSIX shell, use

```sh
lean --trust=0 -o SpiroStandalone.olean SpiroStandalone.lean
LEAN_PATH="$PWD" lean --run ReplaySingle.lean SpiroStandalone
```

Regenerate the standalone source with `python3 flatten.py`. This joins the modules in dependency order and renames one private helper to avoid a conflict. Python is optional for Lean verification.

The two editions have different numbers of generated auxiliary declarations because Lean scopes private declarations to their original modules. The single-file edition is useful for review without importing project build products. Check file integrity with `sha256sum -c SHA256SUMS` from the repository root.
