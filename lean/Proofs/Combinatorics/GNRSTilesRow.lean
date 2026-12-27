import Proofs.Combinatorics.GNRSTilesDisk

/-!
# Appending rectangular tiles

The labels of the left and right tiles may refer to unrelated
graphs. The output graph is their union. An identification of the
two complete seam paths is the only overlap assumption.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Depth Depth.Strip

universe u
variable {V : Type u} {G H : SimpleGraph V}
  {L M N W U O X Y : List V} {a b c d x y e f : V}
  {S T : Set V} {F : Set (List V)}

namespace Row

theorem right_first : four a U b W c O d L ~r
    two b W c (O ++ d :: (L ++ a :: U)) := by
  simpa [four,two] using
    (List.isRotated_append (l := a :: U) (l' := b :: (W ++ c :: (O ++ d :: L))))

theorem joined : four a (U ++ b :: X) e M f (Y ++ c :: O) d L ~r
    two b (X ++ e :: (M ++ f :: Y)) c (O ++ d :: (L ++ a :: U)) := by
  simpa [four,two] using (List.isRotated_append (l := a :: U)
    (l' := b :: (X ++ e :: (M ++ f :: (Y ++ c :: (O ++ d :: L))))))

/-- Grow a row by one rectangle. Every consecutive boundary
position remains in its original order on each horizontal side. -/
theorem extend [Finite V] (R : Row G S a U b W c O d L)
    (D : Disc.Patch H T (four b X e M f Y c W.reverse) F)
    (meet : S ∩ T = nodes (Depth.segment b W c)) :
    Row (G ⊔ tile H T (four b X e M f Y c W.reverse)) (S ∪ T)
      a (U ++ b :: X) e M f (Y ++ c :: O) d L := by
  have eq : four b X e M f Y c W.reverse =
      two b (X ++ e :: (M ++ f :: Y)) c W.reverse := by simp [four,two]
  rw [eq] at D ⊢
  exact ((R.reorder (.inl right_first)).append D meet
    (by simp) (by simp)).reorder (.inl joined.symm)

/-- Read the original perimeter backwards starting at the
lower left corner, ready to receive the last tile. -/
theorem backwards : Surface.Same (four a U b W c O d L)
    (four a L.reverse d O.reverse c W.reverse b U.reverse) := by
  right
  simpa [four] using (List.isRotated_append (l := L.reverse ++ d ::
    (O.reverse ++ c :: (W.reverse ++ b :: U.reverse))) (l' := [a]))

theorem closing : four b X a L.reverse d Y c W.reverse ~r
    four a L.reverse d Y c W.reverse b X := by
  simpa [four] using (List.isRotated_append (l := b :: X)
    (l' := a :: (L.reverse ++ d :: (Y ++ c :: W.reverse))))

theorem restore : Surface.Same (two b U.reverse a X.reverse) (two a U b X) := by
  right
  simpa [two] using (List.isRotated_append (l := X) (l' := a :: (U ++ [b])))

#print axioms right_first
#print axioms joined
#print axioms extend
#print axioms backwards
#print axioms closing
#print axioms restore

end Row
end GNRS.Tiles
