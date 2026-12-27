import Proofs.Combinatorics.GNRSTilesMarks

/-!
# Exact attachments of the three pieces to the original rims

The full ambient perimeter may contain unrelated components.
The first assumed intersection only specifies the two original
bank intervals. The inherited intersections are computed with
the same perimeter, without deleting the new cut endpoints.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Set
open GNRS.Strip (Corners)

universe u
variable {V : Type u} {G H : SimpleGraph V}
  {L M N W U O X Y  : List V} {a b c x y z w : V}
  {S T D K F : Set V} {d : Corners V}
  {l r i j t : ℕ} {pin : Bool → ℕ → V} {bar : ℕ → Set V}
variable {R : Set V} {P : List V}

namespace Location
variable (Z : Location d x y)

theorem bank_union : d.seams = (Z.left M).seams ∪ (Z.right M).seams := by
  ext v
  simp only [Corners.seams,left,right,Z.upper,Z.lower,Depth.segment,Set.mem_union,
    mem_nodes,List.mem_cons,List.mem_append,List.not_mem_nil,or_false]
  tauto

theorem in_left : d.seams ⊆ (Z.left M).seams ∪ nodes Z.rightArc := by
  intro v h
  simp only [Corners.seams,left,Z.upper,Z.lower,Depth.segment,Set.mem_union,
    rightArc,mem_nodes,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at h ⊢
  tauto

theorem in_right : d.seams ⊆ (Z.right M).seams ∪ nodes Z.leftArc := by
  intro v h
  simp only [Corners.seams,right,Z.upper,Z.lower,Depth.segment,Set.mem_union,
    leftArc,mem_nodes,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at h ⊢
  tauto

end Location

theorem Ladder.seams (h : Ladder G S d l r pin bar) : d.seams ⊆ S := by
  have k := h.frame.inside
  rw [d.rim_nodes] at k
  exact Set.subset_union_left.trans k

namespace Bisection
variable (Z : Bisection G S d l r i pin bar)

theorem left_meet (m : S ∩ R = d.seams) : Z.A ∩ R = (Z.site.left Z.M).seams := by
  apply Set.Subset.antisymm
  · rintro x ⟨hx,r⟩
    exact (Z.site.in_left (M := Z.M) (m.subset ⟨Z.split.left hx,r⟩)).resolve_right
      (Set.disjoint_right.mp Z.after hx)
  intro x hx
  exact ⟨Z.left.seams hx,(m.symm.subset
    ((Z.site.bank_union (M := Z.M)).symm.subset (.inl hx))).2⟩

theorem right_meet (m : S ∩ R = d.seams) : Z.B ∩ R = (Z.site.right Z.M).seams := by
  apply Set.Subset.antisymm
  · rintro x ⟨hx,r⟩
    exact (Z.site.in_right (M := Z.M) (m.subset ⟨Z.split.right hx,r⟩)).resolve_right
      (Set.disjoint_right.mp Z.before hx)
  intro x hx
  exact ⟨Z.right.seams hx,(m.symm.subset
    ((Z.site.bank_union (M := Z.M)).symm.subset (.inr hx))).2⟩

end Bisection

namespace Division
variable (E : Division G S d l r i j pin bar)

/-- Three exact intersections using the very same ambient R. -/
theorem meet (m : S ∩ R = d.seams) :
    E.A ∩ R = E.leftBox.seams ∧ E.B ∩ R = E.middleBox.seams ∧ E.C ∩ R = E.rightBox.seams :=
  ⟨E.first.left_meet m,E.second.left_meet (E.first.right_meet m),
    E.second.right_meet (E.first.right_meet m)⟩

/-- Each original flank belongs exclusively to its own outer
piece, endpoints included. -/
theorem flanks :
    Disjoint (nodes (Depth.segment d.r d.N d.a)) (E.B ∪ E.C) ∧
      Disjoint (nodes (Depth.segment d.b d.W d.c)) (E.A ∪ E.B) := by
  rw [E.joined,Set.disjoint_union_right]
  exact ⟨E.first.before.mono_left E.first.site.left_flank,
    E.first.after.mono_left E.first.site.right_flank,
    E.second.after.mono_left E.second.site.right_flank⟩

#print axioms Location.bank_union
#print axioms Location.in_left
#print axioms Location.in_right
#print axioms Ladder.seams
#print axioms Bisection.left_meet
#print axioms Bisection.right_meet
#print axioms meet
#print axioms flanks

end Division
end GNRS.Tiles
