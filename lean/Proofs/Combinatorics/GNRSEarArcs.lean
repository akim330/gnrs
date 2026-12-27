import Proofs.Combinatorics.GNRSEarShelter

/-!
# The arcs of a candidate ear

The ambient and local rims share the central word A, a, W, c, B.
Their complementary arcs are O and Y respectively. Peeling the disk
on the W side replaces a, W, c by the splitting path P, leaving the
two common flanks A and B unchanged.
-/

noncomputable section
namespace GNRS.Ear
open SimpleGraph Disc Set List

variable {V I : Type*} {L P R : List V} {a c : V}

/-- The two ends, the open ear, its two flanks, and the ambient
and local complementary arcs, respectively. -/
structure Arcs (V : Type*) where
  a : V
  c : V
  W : List V
  A : List V
  B : List V
  O : List V
  Y : List V

namespace Arcs

variable (w : Arcs V)

/-- The complementary open arc from c back to a. -/
def band (R : List V) := w.B ++ R ++ w.A

/-- Listing starting at a, before peeling. -/
def rim (R : List V) := w.a :: (w.W ++ w.c :: w.band R)

/-- The shared interval, with middle word P. -/
def center (P : List V) := w.A ++ P ++ w.B

/-- The middle word before peeling. -/
def middle := w.a :: (w.W ++ [w.c])

/-- The full shared interval before peeling. -/
def core := w.center w.middle

lemma rotated (P R : List V) : (P ++ w.band R) ~r (w.center P ++ R) := by
  simpa [band,center,List.append_assoc] using
    (List.isRotated_append (l := P ++ w.B ++ R) (l' := w.A))

lemma initial (R : List V) : w.rim R ~r (w.core ++ R) := by
  simpa [rim,core,middle,List.append_assoc] using w.rotated w.middle R

lemma core_nodes : nodes w.core =
    nodes w.A ∪ (insert w.a (insert w.c (nodes w.W))) ∪ nodes w.B := by
  ext
  simp [core,center,middle,or_left_comm,or_comm,or_assoc]

lemma rim_nodes (R : List V) : nodes (w.rim R) = nodes w.core ∪ nodes R :=
  (rotated_nodes (w.initial R)).trans nodes_append

lemma flank (R : List V) : nodes w.A ∪ nodes w.B ⊆ nodes (w.band R) := by
  rw [band,nodes_append,nodes_append]
  exact fun _ h => h.elim Or.inr fun b => .inl (.inl b)

lemma first : w.a ∈ nodes w.core := by simp [core_nodes]
lemma last : w.c ∈ nodes w.core := by simp [core_nodes]
lemma interior : nodes w.W ⊆ nodes w.core := by
  rw [core_nodes]
  exact fun _ h => .inl (.inr (.inr (.inr h)))

lemma full (R : List V) : nodes (w.rim R) ⊆
    insert w.a (insert w.c (nodes w.W ∪ nodes (w.band R))) := by
  intro x hx
  simpa [rim,or_left_comm,or_assoc] using hx

lemma order {u v x : V} (hu : u ∈ w.A) (hv : v ∈ w.B) (hx : x ∈ P) :
    [u,x,v] <+ w.center P :=
  ((List.singleton_sublist.mpr hu).append
    (List.singleton_sublist.mpr hx)).append (List.singleton_sublist.mpr hv)

/-- Each buffer has an end on each of the two flanks. -/
def Spans (T : I → Set V) : Prop :=
  ∀ i, (T i ∩ nodes w.A).Nonempty ∧ (T i ∩ nodes w.B).Nonempty

lemma span {T : I → Set V} (h : w.Spans T) (nd : (w.center P ++ R).Nodup) (i : I) :
    ∃ a b : Fin (w.center P ++ R).length, b.val < (w.center P).length ∧
      (w.center P ++ R).get a ∈ T i ∧ (w.center P ++ R).get b ∈ T i ∧
      ∀ x, (w.center P ++ R).get x ∈ nodes P → a < x ∧ x < b := by
  obtain ⟨⟨u,tu,au⟩,⟨v,tv,bv⟩⟩ := h i
  have m : v ∈ w.center P := List.mem_append_right _ bv
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp m
  let b : Fin (w.center P ++ R).length := ⟨j.val,by simp; omega⟩
  have eq : (w.center P ++ R).get b = (w.center P).get j := by
    simp [b,List.getElem_append_left j.isLt]
  obtain ⟨a,rfl⟩ := List.mem_iff_get.mp
    (show u ∈ w.center P ++ R from List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ au)))
  refine ⟨a,b,j.isLt,tu,eq.symm ▸ tv,?_⟩
  intro x hx
  rw [← triple_indices nd,eq]
  exact List.sublist_append_of_sublist_left (w.order au bv hx)

end Arcs

#print axioms Arcs
#print axioms Arcs.rotated
#print axioms Arcs.initial
#print axioms Arcs.core_nodes
#print axioms Arcs.rim_nodes
#print axioms Arcs.flank
#print axioms Arcs.first
#print axioms Arcs.last
#print axioms Arcs.interior
#print axioms Arcs.full
#print axioms Arcs.order
#print axioms Arcs.Spans
#print axioms Arcs.span
end GNRS.Ear
