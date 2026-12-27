import Proofs.Combinatorics.GNRSDepthResidual

/-!
# The surviving sites in the three strip orders

The new rim vertices comprise the two new flanks and the unused
open arcs of the old holes. These formulas also give the contact
with a residual graph after the inserted disk is removed.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

open Disc List
variable {L M N A B C D U O : List V} {x y a b c r : V}

variable {P Q X Y : List V} {R R' H F : Set (List V)} {S T : Set V}
  {G : SimpleGraph V} {d : ℕ}

variable {K Z : Set V} {P₀ : SimpleGraph V}
namespace Surface
open Strip

/-- The two paths on the exposed sides of a strip. -/
def flanks (b : V) (X : List V) (c r : V) (Y : List V) (a : V) :=
  nodes (segment b X c) ∪ nodes (segment r Y a)

theorem old_one :
    exposed {four a U b M c O r N} =
      (nodes (segment a U b) ∪ nodes (segment c O r)) ∪ (nodes M ∪ nodes N) := by
  ext
  simp [exposed,four,segment]
  tauto

theorem old_two :
    exposed {two a U b M,two c O r N} =
      (nodes (segment a U b) ∪ nodes (segment c O r)) ∪ (nodes M ∪ nodes N) := by
  rw [exposed_two]
  ext
  simp [two,segment]
  tauto

theorem split_nodes :
    exposed {two b M c X.reverse,two r N a Y.reverse} =
      flanks b X c r Y a ∪ (nodes M ∪ nodes N) := by
  rw [exposed_two]
  ext
  simp [two,flanks,segment]
  tauto

theorem twist_nodes :
    exposed {four b M c Y a N.reverse r X.reverse} =
      flanks b X r c Y a ∪ (nodes M ∪ nodes N) := by
  ext
  simp [exposed,four,flanks,segment]
  tauto

theorem join_nodes :
    exposed {four b M a Y.reverse r N c X.reverse} =
      flanks b X c r Y a ∪ (nodes M ∪ nodes N) := by
  ext
  simp [exposed,four,flanks,segment]
  tauto

theorem flat_sub : flanks b X c r Y a ⊆ nodes (four a U b X c O r Y) := by
  intro x hx
  simp [four,flanks,segment] at hx ⊢
  tauto

theorem twist_sub : flanks b X r c Y a ⊆ nodes (four a U b X r O.reverse c Y) := by
  intro x hx
  simp [four,flanks,segment] at hx ⊢
  tauto

theorem Margin.of_arcs {I J W : Set V}
    (sub : T ⊆ K) (meet : T ∩ exposed R = I) (old : exposed R = I ∪ J)
    (new : exposed R' = W ∪ J) (inside : W ⊆ T) : Margin K T R R' := by
  refine ⟨sub,?_,?_⟩
  · rw [new]
    intro x hx
    exact .inr ((old.subset hx.1).resolve_left (fun m => hx.2 ((meet.superset m).1)))
  rw [old,new]
  exact Set.union_subset (inside.trans Set.subset_union_right)
    (Set.subset_union_right.trans Set.subset_union_left)

#print axioms flanks
#print axioms old_one
#print axioms old_two
#print axioms split_nodes
#print axioms twist_nodes
#print axioms join_nodes
#print axioms flat_sub
#print axioms twist_sub
#print axioms Margin.of_arcs

end Surface
end GNRS.Depth
