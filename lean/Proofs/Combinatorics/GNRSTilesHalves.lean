import Proofs.Combinatorics.GNRSTilesLocation

/-!
# Stable bisection of a rectangular ladder

The new cut may move away from its own bar reserve. Its endpoints
are the prescribed pins, its interior avoids the entire old rim,
and its support misses all other bar reserves. Each child again
has a robust disk frame with every one of its bars intact.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Set
open GNRS.Strip (Corners)

universe u
variable {V : Type u} {G H : SimpleGraph V}
  {L M N W U O X Y P Q U₀ U₁ U₂ O₀ O₁ O₂ : List V} {a b c x y z w : V}
  {S T A B C D K F : Set V} {d : Corners V}
  {l r i j t : ℕ} {pin : Bool → ℕ → V} {bar : ℕ → Set V}

namespace Ladder
variable (R : Ladder G S d l r pin bar)
include R

theorem location (li : l < i) (ir : i < r) :
    Nonempty (Location d (pin true i) (pin false i)) := by
  obtain ⟨UL,UR,s⟩ := List.append_of_mem (R.high _ li ir)
  obtain ⟨OR,OL,t⟩ := List.append_of_mem (R.low _ li ir)
  exact ⟨UL,UR,OL,OR,s,t⟩

theorem before (ir : i < r) (Z : Location d (pin true i) (pin false i))
    (split : SplitAt G S A B (nodes (Depth.segment (pin true i) M (pin false i))))
    (frame : Disc.Frame G A (Z.left M).rim)
    (off : ∀ t, l < t → t < r → t ≠ i →
      Disjoint (nodes (Depth.segment (pin true i) M (pin false i))) (bar t)) :
    Ladder G A (Z.left M) l i pin bar := by
  apply R.restrict le_rfl ir.le split frame Z.left_sub
    (fun t lt ti => off _ lt (ti.trans ir) ti.ne)
  · rw [Z.upper]
    exact List.sublist_append_left ..
  · rw [Z.lower]
    exact List.sublist_append_of_sublist_right ((List.Sublist.refl _).cons _)
  · intro t lt ti
    exact Ear.before_split (Z.upper ▸ R.upper_nd) (Z.upper ▸ R.asc _ _ lt ti ir)
  intro t lt ti
  exact Ear.after_split (Z.lower ▸ R.lower_nd) (Z.lower ▸ R.desc _ _ lt ti ir)

theorem after (li : l < i) (Z : Location d (pin true i) (pin false i))
    (split : SplitAt G S A B (nodes (Depth.segment (pin true i) M (pin false i))))
    (frame : Disc.Frame G B (Z.right M).rim)
    (off : ∀ t, l < t → t < r → t ≠ i →
      Disjoint (nodes (Depth.segment (pin true i) M (pin false i))) (bar t)) :
    Ladder G B (Z.right M) i r pin bar := by
  apply R.restrict li.le le_rfl split.flip frame Z.right_sub
    (fun t it tr => off _ (li.trans it) tr it.ne')
  · rw [Z.upper]
    exact List.sublist_append_of_sublist_right ((List.Sublist.refl _).cons _)
  · rw [Z.lower]
    exact List.sublist_append_left ..
  · intro t it tr
    exact Ear.after_split (Z.upper ▸ R.upper_nd) (Z.upper ▸ R.asc _ _ li it tr)
  intro t it tr
  exact Ear.before_split (Z.lower ▸ R.lower_nd) (Z.lower ▸ R.desc _ _ li it tr)

end Ladder

#print axioms Ladder.location
#print axioms Ladder.before
#print axioms Ladder.after

end GNRS.Tiles
