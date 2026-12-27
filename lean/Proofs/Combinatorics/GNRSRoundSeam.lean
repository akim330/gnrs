import Proofs.Combinatorics.GNRSRoundChain
import Proofs.Combinatorics.GNRSRoundDivide

/-!
# Cutting a side along a specified path

The new boundaries consist of the path traversed in opposite
directions and the complementary old arcs. The cutting path
can have arbitrary additional chords. Even when one of the old
arcs has no internal vertex the two new circuits can be used.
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

/-- The path with endpoints a,b separates the two old arcs U,W.
If the path is a single edge it must be a chord. -/
structure Seam (C : Sheet D S L) (a b : V) (U W P : List V) : Prop where
  order : L ~r two a U b W
  line : Line C.graph a b (Depth.segment a P b)
  middle : nodes P ⊆ C.face \ nodes L
  chord : P = [] → ¬ Border L a b

namespace Seam
variable (h : C.Seam a b U W P)
include h

lemma old : (two a U b W).Nodup := h.order.nodup_iff.mp C.circuit.nd

lemma ne : a ≠ b := fun e => (nodup_cons.mp h.old).1 (by simp [e])

lemma flip : C.Seam b a W U P.reverse := by
  have r : two a U b W ~r two b W a U := by
    simpa [two] using (List.isRotated_append (l := a :: U) (l' := b :: W))
  exact ⟨h.order.trans r,by rw [← Depth.Strip.reverse]; exact h.line.reverse,
    by rw [nodes_reverse]; exact h.middle,
    fun f e => h.chord (by simpa using f) e.symm⟩

lemma old_arc : nodes (Depth.segment a U b) ⊆ nodes L := by
  rw [rotated_nodes h.order]
  intro x m
  simp only [mem_nodes,Depth.segment,two,mem_cons,mem_append,List.not_mem_nil,or_false] at m ⊢
  tauto

lemma arc : nodes W ⊆ nodes L :=
  fun _ m => h.flip.old_arc (by simp [Depth.segment,mem_nodes.mp m])

lemma inside : nodes (Depth.segment a P b) ⊆ C.face := by
  intro x m
  simp only [mem_nodes,Depth.segment,mem_cons,mem_append,List.not_mem_nil,or_false] at m
  rcases m with rfl|m|rfl
  · exact C.rim (h.old_arc (by simp [Depth.segment]))
  · exact (h.middle m).1
  exact C.rim (h.old_arc (by simp [Depth.segment]))

lemma left_nd : (two a P b W).Nodup := by
  have n := nodup_append'.mp (show (Depth.segment a U b ++ W).Nodup by
    simpa [Depth.segment,two] using h.old)
  suffices (Depth.segment a P b ++ W).Nodup by simpa [Depth.segment,two] using this
  refine nodup_append'.mpr ⟨h.line.nd,n.2.1,?_⟩
  intro x m w
  simp only [Depth.segment,mem_cons,mem_append,List.not_mem_nil,or_false] at m
  rcases m with rfl|m|rfl
  · exact n.2.2 (by simp [Depth.segment]) w
  · exact (h.middle m).2 (h.arc w)
  exact n.2.2 (by simp [Depth.segment]) w

lemma left_long : 3 ≤ (two a P b W).length := by
  by_cases e : P = []
  · have w : W ≠ [] := by
      intro r
      exact h.chord e (.inr ((Next.close_arc U b a).rotate
        (by simpa [two,r] using h.order.symm)))
    have := List.length_pos_iff.mpr w
    simp [two]; omega
  have := List.length_pos_iff.mpr e
  simp [two]; omega

lemma left_cycle : Circuit G (two a P b W) := by
  apply Circuit.on_arcs h.left_nd h.left_long
  · exact fun _ _ s => (s.rel h.line.chain).1
  exact fun _ _ s => C.circuit.edge (((next_arcs h.old).mpr (.inr s)).rotate h.order.symm)

lemma left_sub : nodes (two a P b W) ⊆ S := by
  have sub : nodes (Depth.segment a P b) ∪ nodes W ⊆ S :=
    union_subset (fun _ m => (h.inside m).1) (h.arc.trans C.inside)
  rw [← nodes_append] at sub
  simpa [Depth.segment,two] using sub

omit h in
def left (h : C.Seam a b U W P) : Sheet D S (two a P b W) :=
  ⟨C.conn,h.left_cycle,h.left_sub,h.left_cycle.labeling D,C.sign,C.unit⟩

omit h in
def right (h : C.Seam a b U W P) : Sheet D S (two b P.reverse a U) :=
  h.flip.left

#print axioms old
#print axioms ne
#print axioms flip
#print axioms old_arc
#print axioms arc
#print axioms inside
#print axioms left_nd
#print axioms left_long
#print axioms left_cycle
#print axioms left_sub
#print axioms left
#print axioms right

end Seam
#print axioms Seam
end Sheet
end GNRS.Round
