import Proofs.Combinatorics.GNRSRoundSectors

/-!
# The supporting sets of the two sectors

Each sector meets each old circuit exactly in its declared
interval, and the pair meet precisely in the two radial paths.
No unlabeled vertex survives on both sides of either cut.
-/

noncomputable section
open scoped Classical
namespace GNRS.Round
open SimpleGraph Disc Column Set

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Rotation G}
  {x y z a b c d u v : V} {L M N O P Q W U X Y : List V} {A B S T : Set V}

open Depth Depth.Strip List
namespace Sheet

variable {C : Sheet D S L} {H : Sheet D S O}

namespace Cuts
variable (r : C.Cuts H a b c d U W X Y P Q)
include r

variable (s : C.Split H r.sheet r.flip.sheet)
include s

lemma top_meet :
    r.sheet.face ∩ nodes L = nodes (Depth.segment a U b) := by
  rw [s.outer,nodes_quad]
  refine Set.Subset.antisymm ?_ (fun x m => ⟨.inl (.inl m),r.upper m⟩)
  rintro x ⟨(m|m)|(m|m),n⟩
  · exact m
  · exact (Set.disjoint_left.mp r.sep n (r.lower m)).elim
  · exact ((r.left.inside m).2 (.inl n)).elim
  exact ((r.right.inside m).2 (.inl n)).elim

lemma bottom_meet :
    r.sheet.face ∩ H.face = nodes (Depth.segment c X d) := by
  rw [s.inner,nodes_quad]
  refine Set.Subset.antisymm ?_ (fun x m => ⟨.inl (.inr m),r.lower m⟩)
  rintro x ⟨(m|m)|(m|m),n⟩
  · exact (Set.disjoint_left.mp r.sep (r.upper m) n).elim
  · exact m
  · exact ((r.left.inside m).2 (.inr (H.rim n))).elim
  exact ((r.right.inside m).2 (.inr (H.rim n))).elim

omit r s [Fintype V] in
lemma common (nd : (two a U b W).Nodup)
    (m : x ∈ nodes (Depth.segment a U b)) (n : x ∈ nodes (Depth.segment b W a)) :
    x = a ∨ x = b := by
  have d := (nodup_append'.mp (show ((a :: U) ++ (b :: W)).Nodup from nd)).2.2
  simp [Depth.segment] at m n
  by_contra! e
  exact d (by simp [e.1,m.resolve_left e.1 |>.resolve_left e.2] : x ∈ a :: U)
    (by simp [e.2,n.resolve_left e.2 |>.resolve_left e.1])

/-- Both old arcs have exactly the two terminal vertices in
common. Together with the radial interiors these are the seams. -/
theorem meet :
    r.sheet.face ∩ r.flip.sheet.face =
      nodes (Depth.segment b Q d) ∪ nodes (Depth.segment c P.reverse a) := by
  rw [← Depth.Strip.reverse,nodes_reverse]
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    have m := s.meet.subset hx
    rw [nodes_quad] at m
    have n := m.1
    rcases n with (n|n)|(n|n)
    · have t := r.flip.top_meet s.swap |>.subset (show x ∈ _ from ⟨hx.2,r.upper n⟩)
      rcases common r.outer_nd n t with rfl|rfl <;> simp [Depth.segment]
    · have t := r.flip.bottom_meet s.swap |>.subset (show x ∈ _ from ⟨hx.2,H.rim (r.lower n)⟩)
      rcases common r.inner_nd n t with rfl|rfl <;> simp [Depth.segment]
    · exact .inr (by simp [Depth.segment,mem_nodes.mp n])
    exact .inl (by simp [Depth.segment,mem_nodes.mp n])
  rw [s.meet,nodes_quad,nodes_quad]
  intro x m
  simp [Depth.segment] at m ⊢
  tauto

#print axioms top_meet
#print axioms bottom_meet
#print axioms common
#print axioms meet

end Cuts
end Sheet
end GNRS.Round
