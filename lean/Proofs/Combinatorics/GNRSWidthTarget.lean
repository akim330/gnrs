module

public import Proofs.Combinatorics.GNRSExtendData
public import Proofs.Combinatorics.GNRSAssemblyTree

/-!
# The uniform bounded treewidth input

The target of §9 of `Papers/gnrs-article.tex`. Both constants
are fixed before the graph, its tree, lengths and contraction.
This is the uniform version of `GNRS.Extend.Width`.
-/

@[expose] public section

namespace GNRS.Extend
open SimpleGraph Assembly
universe u

/-- Use the same indexed decompositions as in assembly. Here `w`
bounds the cardinalities of all bags, including the root. -/
def WidthTheorem : Prop :=
  ∀ (w : ℕ) (a : ℝ), 0 < a → a ≤ 1/4 →
    ∃ c U : ℝ, 0 < c ∧ 0 < U ∧
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.Connected →
      ∀ (n : ℕ) (T : Decomposition G n), (∀ i, (T.bag i).ncard ≤ w) →
        Width G a c U

end GNRS.Extend
