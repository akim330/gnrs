import Proofs.Combinatorics.GNRSRoundStrip

/-!
# A pair of sides and two radial cuts

The radial interiors avoid both old boundaries, and the two
outer arcs may be chosen by a cut in either original list.
Their lengths can differ and either arc may consist of one edge.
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

/-- The path lies in the open annulus except at its endpoints. -/
structure Radial (C : Sheet D S L) (H : Sheet D S O) (a c : V) (P : List V) : Prop where
  line : Line G a c (Depth.segment a P c)
  inside : nodes P ⊆ C.face \ (nodes L ∪ H.face)

/-- An annulus with two designated cuts. The lists X,Y are
read according to the orientation of the inner circuit. -/
structure Cuts (C : Sheet D S L) (H : Sheet D S O)
    (a b c d : V) (U W X Y P Q : List V) : Prop where
  outer : L ~r two a U b W
  inner : O ~r two c X d Y
  back : nodes O ⊆ C.face
  front : Disjoint (nodes L) H.face
  left : C.Radial H a c P
  right : C.Radial H b d Q
  apart : Disjoint (nodes P) (nodes Q)

namespace Cuts
variable (r : C.Cuts H a b c d U W X Y P Q)
include r

lemma flip : C.Cuts H b a d c W U Y X Q P :=
  ⟨r.outer.trans (List.isRotated_append (l := a :: U) (l' := b :: W)),
    r.inner.trans (List.isRotated_append (l := c :: X) (l' := d :: Y)),
    r.back,r.front,r.right,r.left,r.apart.symm⟩

lemma outer_nd : (two a U b W).Nodup := r.outer.nodup_iff.mp C.circuit.nd
lemma inner_nd : (two c X d Y).Nodup := r.inner.nodup_iff.mp H.circuit.nd

lemma sep : Disjoint (nodes L) (nodes O) := r.front.mono_right (fun _ m => H.rim m)

lemma upper : nodes (Depth.segment a U b) ⊆ nodes L := by
  rw [rotated_nodes r.outer,Seam.nodes_two]
  exact Set.subset_union_left

lemma lower : nodes (Depth.segment c X d) ⊆ nodes O := by
  rw [rotated_nodes r.inner,Seam.nodes_two]
  exact Set.subset_union_left

lemma top : a ∈ L := r.upper (by simp [Depth.segment])
lemma bottom : c ∈ O := r.lower (by simp [Depth.segment])

lemma upper_nd : (Depth.segment a U b).Nodup :=
  (nodup_append'.mp (show (Depth.segment a U b ++ W).Nodup by
    simpa [Depth.segment,two] using r.outer_nd)).1

lemma lower_nd : (Depth.segment c X d).Nodup :=
  (nodup_append'.mp (show (Depth.segment c X d ++ Y).Nodup by
    simpa [Depth.segment,two] using r.inner_nd)).1

lemma outside_left : Disjoint (nodes P) (nodes L ∪ nodes O) := by
  apply Set.disjoint_left.mpr
  intro x m z
  exact (r.left.inside m).2 (z.imp_right fun n => H.rim n)

omit r [Fintype V] in
lemma dis (h : Disjoint (nodes P) (nodes Q)) : P.Disjoint Q :=
  fun _ p q => Set.disjoint_left.mp h p q

omit r [Fintype V] in
lemma quad (a b c d : V) (U X P Q : List V) :
    four a U b Q d X.reverse c P.reverse =
      Depth.segment a U b ++ Q ++ (Depth.segment c X d).reverse ++ P.reverse := by
  simp [four,Depth.segment]

lemma nd : (four a U b Q d X.reverse c P.reverse).Nodup := by
  have s := r.outside_left.mono_right (Set.union_subset_union r.upper r.lower)
  have t := r.flip.outside_left.mono_right (Set.union_subset_union r.upper r.lower)
  rw [quad]
  refine nodup_append'.mpr ⟨nodup_append'.mpr ⟨nodup_append'.mpr ⟨r.upper_nd,?_,?_⟩,
    List.nodup_reverse.mpr r.lower_nd,?_⟩,?_,?_⟩
  · exact (nodup_append'.mp (nodup_cons.mp r.right.line.nd).2).1
  · exact dis (t.mono_right Set.subset_union_left).symm
  · apply dis
    rw [nodes_append,nodes_reverse]
    exact Set.disjoint_union_left.mpr
      ⟨r.sep.mono r.upper r.lower,t.mono_right Set.subset_union_right⟩
  · exact List.nodup_reverse.mpr (nodup_append'.mp (nodup_cons.mp r.left.line.nd).2).1
  · apply dis
    rw [nodes_append,nodes_append,nodes_reverse,nodes_reverse]
    exact Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
      ⟨(s.mono_right Set.subset_union_left).symm,r.apart.symm⟩,
      (s.mono_right Set.subset_union_right).symm⟩

#print axioms flip
#print axioms outer_nd
#print axioms inner_nd
#print axioms sep
#print axioms upper
#print axioms lower
#print axioms top
#print axioms bottom
#print axioms upper_nd
#print axioms lower_nd
#print axioms outside_left
#print axioms dis
#print axioms quad
#print axioms nd

end Cuts
#print axioms Radial
#print axioms Cuts
end Sheet
end GNRS.Round
