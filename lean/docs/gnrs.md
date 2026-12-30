# The GNRS theorem

This describes the scope of the Lean formalization related to [The GNRS conjecture via prescribed heights](../../preprints/The-GNRS-conjecture-via-prescribed-heights-December-27-2026/paper.pdf).

## Scope

The library proves Theorems 1.1 and 1.3 of the paper. This page explains Theorem 1.1, `GNRS.gnrs`. For every finite graph $H$ there is a constant $C\ge1$ such that, for every finite connected graph $G$ without an $H$ minor and all positive real edge lengths on $G$, there are a finite index set and a map $f$ into real $\ell_1$ on that set with

$$d(x,y)\le\|f(x)-f(y)\|_1\le C\,d(x,y)$$

for all vertices $x,y$. Here $d$ is the shortest-path distance.

## Reading the statement

All definitions are in [GNRSProblem.lean](../Proofs/Combinatorics/GNRSProblem.lean), except `Signed.cost`, which is in [SignedPotential.lean](../Proofs/Combinatorics/SignedPotential.lean).

| Lean | Meaning |
| --- | --- |
| `Minor H G` | Pairwise disjoint branch sets, each inducing a connected and so nonempty subgraph of `G`, with an edge of `G` between the sets of any two adjacent vertices of `H` |
| `Lengths G l` | `l` is positive and symmetric on the edges of `G`. Values on other pairs are unrestricted and unused |
| `Signed.cost l p` | Sum of `l` along the walk `p` |
| `distance G l x y` | Infimum of the costs of all walks from `x` to `y` |
| `Embeds d C` | A map into `PiLp 1` over a finite index type with `d ≤ dist ≤ C * d` for every pair |
| `Forbidding H` | One `C ≥ 1` that works for every finite connected `G` without an `H` minor and every `l` |
| `Conjecture` | `Forbidding H` for every finite `H` |

Three points to check:

- The constant is chosen after `H` and before `G`, its number of vertices and its edge lengths.
- `H` may be disconnected or have isolated vertices. If `H` is empty it is a minor of every graph, and the statement is vacuous.
- Connected graphs in Mathlib are nonempty. One-vertex graphs are included.

## Prescribed heights

[`GNRS.prescribed_heights`](../Proofs/Combinatorics/GNRSHeightTheorem.lean) is Theorem 1.3. For every finite `H` it gives one factor `c` with `0 < c ≤ 1` such that every finite graph without an `H` minor satisfies `Componentwise G c`: each connected component, in its own metric, has property $\mathcal H(c)$ of Definition 1.2. The property is `Prescribed` in [GNRSHeightProperty.lean](../Proofs/Combinatorics/GNRSHeightProperty.lean).

## Minor-closed families and zero lengths

[`GNRS.Family.gnrs_family`](../Proofs/Combinatorics/GNRSFamily.lean) is the version for proper minor-closed families of finite graphs. It allows edges of length zero, so the distance may vanish between distinct vertices. It follows from `GNRS.gnrs`, with the constant at most doubled.

[`GNRS.LeftToSolve.main`](../Proofs/Combinatorics/GNRSLeftToSolve.lean) derives from it the exact statement given at [Left to Solve](https://lefttosolve.com/p/wp-gnrs-conjecture), whose target is the sequence space $\ell_1$.

## Not formalized

None of these is needed for the Lean proof of the main theorem, which is complete.

- Corollary 12.1 and Appendix B.
- The passage from an arbitrary embedding to a cellular one, and the disconnected case in Section 11. The formal structure theorem supplies connected cellular cores directly.
- The outside theorems the paper cites, as they are stated there. Lean proves versions sufficient for this argument, including a weaker form of the graph minor structure theorem.

## Main steps

| Step | Lean |
| --- | --- |
| Planar radial law | [`planarRadial`](../Proofs/Combinatorics/GNRSColumnPlanarRadial.lean) |
| Prescribed heights on planar graphs | [`planar_height`](../Proofs/Combinatorics/GNRSMetricTheorem.lean) |
| Bounded treewidth | [GNRSWidth.lean](../Proofs/Combinatorics/GNRSWidth.lean) |
| Assembly on a tree of pieces | [GNRSAssemblyTheorem.lean](../Proofs/Combinatorics/GNRSAssemblyTheorem.lean) |
| GNRS from the structure theorem | [`gnrs_of_structure`](../Proofs/Combinatorics/GNRSMetricTheorem.lean) |
| Structure theorem from six surgery stages | [`gnrs_of_stages`](../Proofs/Combinatorics/GNRSFinishConstants.lean) |
| Final theorem | [`gnrs`](../Proofs/Combinatorics/GNRSTheorem.lean) |

## Comparator link

| Result | Comparator statement |
| --- | --- |
| `GNRS.gnrs` and `GNRS.Family.gnrs_family` | [GNRS.lean](../ComparatorChallenges/GNRS.lean) |
