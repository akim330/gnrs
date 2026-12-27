import Proofs.Combinatorics.GNRSRoundSeam

/-!
# Exact partition for the specified cut

The first step of the cutting path belongs to the original side
in both directions. The new rims traverse it in opposite directions.
This fixes the common additive constant in the directed-edge identity.
-/

noncomputable section
open scoped Classical
namespace GNRS.Round
open SimpleGraph Disc Column Set

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Rotation G}
  {x y z a b c d u v : V} {L M N O P Q W U : List V} {A B S T : Set V}

open Depth Depth.Strip List
namespace Sheet
variable {C : Sheet D S L}

namespace Seam
variable (h : C.Seam a b U W P)
include h

lemma forward (s : Step (Depth.segment a P b) x y) : Next (two a P b W) x y :=
  (next_arcs h.left_nd).mpr (.inl s)

lemma backward (s : Step (Depth.segment a P b) x y) : Next (two b P.reverse a U) y x :=
  h.flip.forward (by rw [← Depth.Strip.reverse]; exact s.reverse)

lemma initial (s : Step (Depth.segment a P b) a y) : ¬ Border L a y := by
  intro edge
  by_cases empty : P = []
  · have z : Step (Depth.segment a P b) a b := ⟨[],[],by simp [Depth.segment,empty]⟩
    exact h.chord empty ((s.next.succ z.next h.line.nd) ▸ edge)
  rcases s.middle empty with m|m
  · exact (h.middle m).2 edge.left
  exact (h.middle m).2 edge.right

theorem divides : C.Divides h.left h.right := by
  obtain ⟨y,s⟩ := Step.out h.line.start h.line.last h.ne
  have base : C.count a y = h.left.count a y + h.right.count a y := by
    rw [h.left.forward (h.forward s),h.right.backward (h.backward s),
      C.both (s.rel h.line.chain) (h.initial s)]
    norm_num
  exact fun _ _ hx _ _ => C.sum h.left h.right
    (loop_split h.order C.circuit.nd h.left_nd h.flip.left_nd) rfl rfl
    (h.inside h.line.start).1 base hx _

omit [Fintype V] h in
lemma nodes_two (a b : V) (U W : List V) :
    nodes (two a U b W) = nodes (Depth.segment a U b) ∪ nodes W := by
  rw [← nodes_append]
  simp [two,Depth.segment]

lemma overlap : h.left.face ∩ h.right.face = nodes (Depth.segment a P b) := by
  have old := nodup_append'.mp
    (show (Depth.segment a U b ++ W).Nodup by simpa [Depth.segment,two] using h.old)
  have l := nodes_two a b P W
  have r := nodes_two b a P.reverse U
  rw [← Depth.Strip.reverse,nodes_reverse] at r
  ext x
  constructor
  · intro hx
    have k := h.divides.meet hx
    rw [l,r] at k
    by_contra no
    have w := k.1.resolve_left no
    have u := k.2.resolve_left no
    exact old.2.2 (by simp [Depth.segment,mem_nodes.mp u]) w
  intro m
  exact ⟨h.left.rim (show x ∈ nodes _ by rw [l]; exact .inl m),
    h.right.rim (show x ∈ nodes _ by rw [r]; exact .inl m)⟩

/-- Every vertex shared by the two new disks has an edge
along the common seam. -/
theorem shared (m : x ∈ h.left.face ∩ h.right.face) :
    ∃ y, (Next (two a P b W) x y ∧ Next (two b P.reverse a U) y x) ∨
         (Next (two a P b W) y x ∧ Next (two b P.reverse a U) x y) := by
  obtain ⟨y,k|k⟩ := h.line.incident h.ne (h.overlap.subset m)
  · exact ⟨y,.inl ⟨h.forward k,h.backward k⟩⟩
  exact ⟨y,.inr ⟨h.forward k,h.backward k⟩⟩

#print axioms forward
#print axioms backward
#print axioms initial
#print axioms divides
#print axioms nodes_two
#print axioms overlap
#print axioms shared

end Seam
end Sheet
end GNRS.Round
