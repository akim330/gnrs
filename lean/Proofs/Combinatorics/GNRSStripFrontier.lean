import Proofs.Combinatorics.GNRSStripRooted

/-!
# Planar geometry at one bank of a strip window

In the local graph X both spare bars are absent. When leaving the
region U containing the active arc A, one reaches the inner frontier.
On the planar side P one can then follow that frontier to a spare bar
and return to an unused rim vertex z along the bar. This works also
when the two opposite frontiers lie on distinct rims.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Set List

variable {V : Type*}

/-- A and B are the local upper and lower lists, with A read in
the order in which it occurs on the test perimeter. -/
structure Frontier (X : SimpleGraph V) (I : Set V) (A B : List V) where
  P : SimpleGraph V
  z : V
  U : Set V
  clear : Clear P Set.univ (A ++ [z])
  start : nodes A ⊆ U
  away : Disjoint U I
  opposite : Disjoint U (nodes B)
  stop : ∀ ⦃x y⦄, x ∈ U → X.Adj x y →
    P.Adj x y ∧ (y ∈ U ∨ (y ∈ I ∧ Via P Uᶜ y z))

/-- A layer separates A from the deeper interior of X. -/
def Barrier (X : SimpleGraph V) (I : Set V) (A : List V) (L : Set V) : Prop :=
  ∃ U, nodes A ⊆ U ∧ Disjoint U I ∧ ∀ ⦃x y⦄, x ∈ U → X.Adj x y → y ∈ U ∨ y ∈ L

#print axioms Frontier
#print axioms Barrier
end GNRS.Strip
