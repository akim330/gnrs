import Proofs.Combinatorics.GNRSTilesRow

/-!
# Closing the row to form an annulus

The final tile shares the right and left seams. This is a
two-interval attachment in one hole, so genus remains zero.
The resulting two lists record the actual lower and upper sides
in their original orientations.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Depth Depth.Strip

universe u
variable {V : Type u} {G H : SimpleGraph V}
  {L M N W U O X Y : List V} {a b c d x y e f : V}
  {S T : Set V} {F : Set (List V)}

/-- An annulus on the original graph, with two exposed circuits. -/
structure Ring (G : SimpleGraph V) (S : Set V) (L M : List V) : Prop where
  separate : Separate L M
  model : ∃ A : Surface S {L,M} 2, ∀ x y, A.Edge x y ↔ G.Adj x y

namespace Ring
variable (R : Ring G S L M)
include R

theorem swap : Ring G S M L := by
  obtain ⟨A,h⟩ := R.model
  exact ⟨⟨R.separate.second,R.separate.first,R.separate.tall,R.separate.long,
    R.separate.apart.symm⟩,A.reindex (Set.pair_comm _ _),h⟩

theorem reorder (left : Surface.Same L X) (right : Surface.Same M Y) :
    Ring G S X Y := by
  obtain ⟨A,h⟩ := R.model
  have same (x y : V) : Rim {L,M} x y ↔ Rim {X,Y} x y := by
    simpa only [Set.union_empty] using left.two right ∅ x y
  exact ⟨left.separate right R.separate,A.reorder same,h⟩

theorem boundary (side : Border L x y) : G.Adj x y := by
  obtain ⟨A,h⟩ := R.model
  exact (h _ _).mp (A.listed ⟨L,Set.mem_insert _ _,side⟩)

theorem inside : nodes L ⊆ S := by
  obtain ⟨A,_⟩ := R.model
  exact Strip.listed A (Set.mem_insert _ _) ((by decide : 2 ≤ 3).trans R.separate.long)

end Ring

/-- Close a row. Each horizontal circuit must have at least three
vertices. For a row formed with at least one extension, both
bounds follow from the internal joins on the two sides. -/
theorem Row.close [Finite V] (R : Row G S a U b W c O d L)
    (D : Disc.Patch H T (four b X a L.reverse d Y c W.reverse) F)
    (meet : S ∩ T = nodes (Depth.segment b W c) ∪ nodes (Depth.segment d L a))
    (bottom : 0 < U.length + X.length) (top : 0 < O.length + Y.length) :
    Ring (G ⊔ tile H T (four b X a L.reverse d Y c W.reverse)) (S ∪ T)
      (two a U b X) (two c O d Y) := by
  have old := R.reorder backwards
  obtain ⟨A,edges⟩ := old.model
  have same : S ∩ T = nodes (Depth.segment a L.reverse d) ∪
      nodes (Depth.segment c W.reverse b) := by
    rw [← Strip.reverse,← Strip.reverse,nodes_reverse,nodes_reverse,Set.union_comm,meet]
  have eq : ∀ Z : List V, {Z} = (insert Z ∅ : Set (List V)) := by simp
  obtain ⟨sep,B,visible⟩ := (A.reindex (eq _)).split_strip (H := ∅) (D.rotate closing) old.nd same
    (by simp [Rim]) (by simpa using top) (by simpa using bottom)
  have h : Ring (G ⊔ tile H T (four b X a L.reverse d Y c W.reverse)) (S ∪ T)
      (two d O.reverse c Y.reverse) (two b U.reverse a X.reverse) := by
    refine ⟨sep,B.reindex (by simp),?_⟩
    intro x y
    change B.Edge x y ↔ _
    exact (visible x y).trans (or_congr (edges x y) (sides D))
  exact h.swap.reorder restore restore

#print axioms Ring
#print axioms Ring.swap
#print axioms Ring.reorder
#print axioms Ring.boundary
#print axioms Ring.inside
#print axioms Row.close

end GNRS.Tiles
