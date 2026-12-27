import Proofs.Combinatorics.GNRSRoundCut

/-!
# Gluing polygonal disks along a path with chords

The perimeter and Euler equations use the actual seam length.
Chords between vertices of the seam are allocated by the directed
partition theorem, so the two lists of internal faces are disjoint.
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

variable {F J : Set (List V)}

lemma arrows_eq (p : Patch C.graph C.face L F) : darts F = C.arrows := by
  ext ⟨x,y⟩
  exact p.uses x y

lemma incident (p : Patch C.graph C.face L F) (m : Inc F x y) : x ∈ C.face :=
  m.elim (fun u => ((p.uses _ _).mp u).1) (fun u => ((p.uses _ _).mp u).2.1)

lemma occurs (p : Patch C.graph C.face L F) (n : Next L x y) : Uses F x y :=
  (p.uses _ _).mpr (C.forward_arrow n)

namespace Seam
variable (h : C.Seam a b U W P)
  (p : Patch h.left.graph h.left.face (two a P b W) F)
  (q : Patch h.right.graph h.right.face (two b P.reverse a U) J)
include h p q

lemma separate : Disjoint (darts F) (darts J) := by
  rw [arrows_eq p,arrows_eq q]
  exact h.divides.disjoint

lemma share : Share F J := by
  intro x y z e f
  obtain ⟨v,⟨l,r⟩|⟨l,r⟩⟩ := h.shared ⟨incident p e,incident q f⟩
  · exact ⟨v,.inl (occurs p l),.inr (occurs q r)⟩
  exact ⟨v,.inr (occurs p l),.inl (occurs q r)⟩

lemma euler :
    2*C.face.ncard + 2*(F ∪ J).ncard = (darts (F ∪ J)).ncard + L.length + 2 := by
  have v := Set.ncard_union_add_ncard_inter h.left.face h.right.face
  rw [← h.divides.union,h.overlap,nodes_ncard h.line.nd] at v
  have e := h.separate p q
  rw [Set.ncard_union_eq (p.toFaces.separate e) p.finite q.finite,darts_union,
    Set.ncard_union_eq e,h.order.perm.length_eq]
  have l := p.euler
  have r := q.euler
  simp only [Depth.segment,two,List.length_append,List.length_cons,List.length_reverse,
    List.length_nil] at l r v ⊢
  omega

theorem glue : Patch C.graph C.face L (F ∪ J) := by
  refine ⟨p.toFaces.union q.toFaces (h.separate p q) (h.share p q),
    C.circuit.nd,C.circuit.long,fun _ m => C.rim m,C.access,?_,h.euler p q⟩
  intro x y
  change (x,y) ∈ darts (F ∪ J) ↔ (x,y) ∈ C.arrows
  rw [darts_union,arrows_eq p,arrows_eq q,h.divides.cover]

#print axioms separate
#print axioms share
#print axioms euler
#print axioms glue

end Seam
#print axioms arrows_eq
#print axioms incident
#print axioms occurs
end Sheet
end GNRS.Round
