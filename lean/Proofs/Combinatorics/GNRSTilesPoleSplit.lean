import Proofs.Combinatorics.GNRSTilesPolePair

/-!
# Partitioning a circulation into rim and interior

Each part is balanced away from the rim. Their completions at the
pole have opposite rows there, so their local comparison sums at
the pole agree. Flatness equates their ordinary comparison sums.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Column.Spin Depth

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {L M : List V}
  {x y z a b : V} {S T : Set V} {c d : V → V → ℤ}

namespace Pole

def row (L : List V) (x : V) := {y | Border L x y}

def rim (L : List V) (c : V → V → ℤ) (x : V) := restrict (row L x) (c x)

def inner (L : List V) (c : V → V → ℤ) (x : V) := restrict (row L x)ᶜ (c x)

variable (u : Circulation G c)
include u

theorem rim_partial (L : List V) : Partial G L (rim L c) := by
  constructor
  · intro x y
    have e : y ∈ row L x ↔ x ∈ row L y := ⟨Border.symm,Border.symm⟩
    simp only [rim,restrict,e]
    split
    · exact u.anti _ _
    simp
  · intro x y h
    simp [rim,restrict,u.support _ _ h]
  intro x m
  exact Finset.sum_eq_zero fun y _ =>
    ite_eq_right (show y ∉ row L x from fun h => m (Border.left h))

theorem inner_partial (L : List V) : Partial G L (inner L c) := by
  constructor
  · intro x y
    have e : y ∈ row L x ↔ x ∈ row L y := ⟨Border.symm,Border.symm⟩
    simp only [inner,restrict,Set.mem_compl_iff,e]
    split
    · exact u.anti _ _
    simp
  · intro x y h
    simp [inner,restrict,u.support _ _ h]
  intro x m
  refine Eq.trans (Finset.sum_congr rfl ?_) (u.balance x)
  intro y _
  exact ite_eq_left (show y ∈ (row L x)ᶜ from fun h => m (Border.left h))

theorem opposite (L : List V) :
    lift (inner L c) none = -(lift (rim L c) none) := by
  funext y
  cases y with
  | none => exact neg_zero.symm
  | some x =>
    change (∑ i, inner L c x i) = -(∑ i, rim L c x i)
    apply eq_neg_of_add_eq_zero_left
    rw [← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl ?_) (u.balance x)
    intro y _
    by_cases t : y ∈ row L x <;> simp [inner,rim,restrict,t]

theorem First.equal {D : Rotation (cone G L)} (h : First D) (v : Circulation G d) :
    ∑ x, pair (rank D x) (inner L c x) (inner L d x) =
      ∑ x, pair (rank D x) (rim L c x) (rim L d x) := by
  rw [h.all (inner_partial u L) (inner_partial v L),
    h.all (rim_partial u L) (rim_partial v L),opposite u,opposite v]
  simp [pair]

#print axioms row
#print axioms rim
#print axioms inner
#print axioms rim_partial
#print axioms inner_partial
#print axioms opposite
#print axioms First.equal

end Pole
end GNRS.Tiles
