module

public import Proofs.Combinatorics.GNRSWidthSeparator
public import Proofs.Combinatorics.GNRSWidthAvoidProgram
public import Proofs.Combinatorics.GNRSWidthAvoidUniform

/-!
# The uniform bounded treewidth theorem

Completes §9 of `Papers/gnrs-article.tex`. The maximum of the
two reservation budgets suffices because the schedules use two
different laws. Choose the common list size and amplitude before
seeing the graph, its metric, the decomposition and its height.
-/

@[expose] public section

namespace GNRS.Width
open Assembly

universe u

/-- Both finite scheduling procedures with uniform constants. -/
theorem engines : Engines.{u} := by
  intro k a _ ha _
  let r := max (4 * k.choose 2 + 1) (Schedule.capacity (max 1 k))
  obtain ⟨C⟩ := setup k (perScale k a) r (cover_pos k) (unit_pos k ha) (orderUnit_pos k ha)
  have bound : C.a ≤ 1 := by linarith only [C.slack,C.resolve.pos]
  refine ⟨C.a,C.slots,C.amp,bound,C.positive,?_⟩
  intro V _ G n D l h P _
  exact ⟨P.pair_engine C (le_max_left _ _),P.separator_engine C (le_max_right _ _)⟩

end GNRS.Width

namespace GNRS.Extend

universe u

/-- A common lower factor and common ball-variation bound for
every positive weighting and every prescribed contraction on
every connected graph with bags of bounded cardinality. -/
theorem widthTheorem : WidthTheorem.{u} := Width.Engines.width Width.engines

end GNRS.Extend
