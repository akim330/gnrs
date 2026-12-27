import Proofs.Combinatorics.GNRSTilesProtected

/-!
# Inheritance of unselected bars

A cut keeps a contiguous run of the old bars in either child.
Only membership of their pin positions has to be checked anew.
Order follows by restricting a sublist of a simple list.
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

theorem upper_nd : d.U.Nodup := by
  have h := (List.nodup_cons.mp R.frame.nd).2
  exact (List.nodup_append'.mp h).1

theorem lower_nd : d.O.Nodup := by
  have h := (List.nodup_cons.mp R.frame.nd).2
  have k := (List.nodup_cons.mp (List.nodup_append'.mp h).2.1).2
  have e := (List.nodup_cons.mp (List.nodup_append'.mp k).2.1).2
  exact (List.nodup_append'.mp e).1

/-- The same reserves and pins may be reused on the subrectangle. -/
theorem restrict {e : Corners V} (lo : l ≤ i) (hi : j ≤ r)
    (split : SplitAt G S A B K) (frame : Disc.Frame G A e.rim)
    (inside : nodes e.rim ⊆ nodes d.rim ∪ K)
    (off : ∀ t, i < t → t < j → Disjoint K (bar t))
    (top : e.U <+ d.U) (bot : e.O <+ d.O)
    (high : ∀ t, i < t → t < j → pin true t ∈ e.U)
    (low : ∀ t, i < t → t < j → pin false t ∈ e.O) :
    Ladder G A e i j pin bar := by
  refine ⟨frame,?_,fun x y ix xy yj => R.apart _ _ (lo.trans_lt ix) xy (yj.trans_le hi),
    high,low,?_,?_⟩
  · intro t lt tr
    apply split.carry (R.thread _ (lo.trans_lt lt) (tr.trans_le hi)) (off t lt tr)
      frame.inside inside
    · simp [Corners.rim,Depth.Strip.four,high t lt tr]
    simp [Corners.rim,Depth.Strip.four,low t lt tr]
  · intro x y ix xy yj
    exact Ear.pair_restrict R.upper_nd top (high _ ix (xy.trans yj)) (high _ (ix.trans xy) yj)
      (R.asc _ _ (lo.trans_lt ix) xy (yj.trans_le hi))
  intro x y ix xy yj
  exact Ear.pair_restrict R.lower_nd bot (low _ (ix.trans xy) yj) (low _ ix (xy.trans yj))
    (R.desc _ _ (lo.trans_lt ix) xy (yj.trans_le hi))

#print axioms upper_nd
#print axioms lower_nd
#print axioms restrict

end Ladder
end GNRS.Tiles
