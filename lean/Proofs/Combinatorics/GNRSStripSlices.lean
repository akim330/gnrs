import Proofs.Combinatorics.GNRSStripCorners
import Proofs.Combinatorics.GNRSEarThread

/-!
# Cutting out the middle strip

The two initial bars and the outer guards are pairwise disjoint.
Protect the second bar and all guards during the first stable cut.
The whole second bar remains connected on the retained side. Then
protect every surviving guard during the second cut. The guards
cannot remain on the final side because they reach only old terminals
in the two discarded intervals.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Ear Set List

variable {V : Type*} {G : SimpleGraph V} {K B X Y : Set V} {d : Corners V} {P Q : List V}

/-- Two disjoint initial bars and a set of guards with paths to
the two old intervals W,N. -/
structure Seeds (G : SimpleGraph V) (K : Set V) (d : Corners V) (B X Y : Set V) : Prop where
  first : d.W ≠ []
  second : d.N ≠ []
  right : Thread G K (nodes d.rim) d.b d.c X
  left : Thread G K (nodes d.rim) d.r d.a Y
  dis : Disjoint X Y
  out : B ⊆ K
  offX : Disjoint B X
  offY : Disjoint B Y
  guide : Disc.Access G B (nodes d.W ∪ nodes d.N)

/-- The actual cuts may replace the two original bars while
retaining their endpoints and disjointness from the outer guards. -/
structure Slices (G : SimpleGraph V) (K : Set V) (d : Corners V) (P Q : List V) : Prop where
  first : Slice G K d.b d.c d.W d.firstArc P
  second : Slice G (d.middle G K P) d.r d.a d.N (d.secondArc P) Q

namespace Seeds
variable (h : Seeds G K d B X Y)
include h

lemma right_cut [Finite V] (f : Frame G K d.rim) :
    ∃ P, Slice G K d.b d.c d.W d.firstArc P ∧ Disjoint (nodes P) (B ∪ Y) := by
  have frame := f.rotate d.first_rotation
  have g : Disc.Access G (B ∪ Y) (nodes d.W ∪ nodes d.firstArc) := by
    rintro z (b|y)
    · obtain ⟨u,m,t⟩ := h.guide z b
      exact ⟨u,m.imp_right (fun u => d.first_n u),t.mono subset_union_left⟩
    exact ⟨d.r,.inr d.first_r,Via.along h.left.conn subset_union_right y h.left.left⟩
  apply cut frame h.first (List.ne_nil_of_mem (mem_nodes.mp d.first_r))
    (union_subset h.out h.left.sub) g
  refine Via.along h.right.conn ?_ h.right.left h.right.right
  intro v hv
  refine ⟨h.right.sub hv,?_⟩
  rintro (m|b|y)
  · have old : v ∈ nodes d.rim := by
      rw [rotated_nodes d.first_rotation]
      exact List.mem_cons_of_mem _ (List.mem_append.mpr (m.imp_right (List.mem_cons_of_mem _)))
    have ne := terminal_off frame.nd m
    exact (h.right.ends _ hv old).elim ne.1 ne.2
  · exact Set.disjoint_left.mp h.offX b hv
  exact Set.disjoint_left.mp h.dis hv y

theorem slices [Finite V] (f : Frame G K d.rim) :
    ∃ P Q, Slices G K d P Q ∧ Disjoint B (d.final G K P Q) := by
  obtain ⟨P,s,off⟩ := h.right_cut f
  have offB := off.mono_right (subset_union_left : B ⊆ B ∪ Y)
  have offY := off.mono_right (subset_union_right : Y ⊆ B ∪ Y)
  let M := d.middle G K P
  have r : d.r ∈ M := .inr (s.right_sub d.first_r)
  have keep : Y ⊆ M := stays h.left.sub h.left.conn h.left.left r offY
  have first := s.right_frame.rotate (d.second_rotation P)
  have survive := survives s h.out offB h.guide
  have guide : Disc.Access G (B ∩ M) (nodes d.N ∪ nodes (d.secondArc P)) := by
    intro x hx
    obtain ⟨u,m,p⟩ := survive x hx
    exact ⟨u,.inl m,p⟩
  have ne : d.secondArc P ≠ [] :=
    List.ne_nil_of_mem (List.mem_append_left _ (List.mem_append_right _ s.chord.start))
  have start : Via G (M \ (nodes d.N ∪ nodes (d.secondArc P) ∪ (B ∩ M))) d.r d.a := by
    refine Via.along h.left.conn ?_ h.left.left h.left.right
    intro v hv
    refine ⟨keep hv,?_⟩
    rintro (m|b)
    · have old := d.second_old m (Set.disjoint_right.mp offY hv)
      have inside : v ∈ nodes d.rim := by
        rw [rotated_nodes d.old_order]
        exact List.mem_cons_of_mem _ (List.mem_append.mpr (old.imp_right (List.mem_cons_of_mem _)))
      have ne := terminal_off (f.rotate d.old_order).nd old
      exact (h.left.ends _ hv inside).elim ne.1 ne.2
    exact Set.disjoint_left.mp h.offY b.1 hv
  obtain ⟨Q,t,apart⟩ := cut first h.second ne inter_subset_right guide start
  refine ⟨P,Q,⟨s,t⟩,?_⟩
  exact Set.disjoint_left.mpr fun _ b y =>
    Set.disjoint_left.mp (gone t inter_subset_right apart survive) ⟨b,t.side.sub y⟩ y

end Seeds

#print axioms Seeds
#print axioms Slices
#print axioms Seeds.right_cut
#print axioms Seeds.slices
end GNRS.Strip
