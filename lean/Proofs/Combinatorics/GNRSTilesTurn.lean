import Proofs.Combinatorics.GNRSTilesJoin

/-!
# Reading a tile from another side

The graph and support stay unchanged. Only the starting corner
and the reading direction of the circumference move.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Depth Depth.Strip List

universe u
variable {V : Type u} {G H P : SimpleGraph V}
  {S T K D : Set V} {d n q m : ℕ} {A B C F : Set (List V)}
  {L M N X Y U O W Z I J I' J' W' : List V} {a b c r e f g h x y : V}

namespace Row

theorem quarter (s : Row G S a U b W c O r L) : Row G S b W c O r L a U := by
  apply s.reorder
  left
  simpa [four] using (List.isRotated_append (l := a :: U)
    (l' := b :: (W ++ c :: (O ++ r :: L))))

theorem back (s : Row G S a U b W c O r L) : Row G S r L a U b W c O :=
  s.quarter.quarter.quarter

/-- The near side used to come first and the old rim was the
opposite side. Now begin with the old rim, reversing the order. -/
theorem turn (s : Row G S a U b W c O r L) :
    Row G S r O.reverse c W.reverse b U.reverse a L.reverse :=
  quarter (s.reorder backwards)

/-- Reverse both horizontal edges and exchange the vertical sides. -/
theorem reflect (s : Row G S a U b W c O r L) :
    Row G S b U.reverse a L.reverse r O.reverse c W.reverse :=
  back (s.reorder backwards)

/-- Convenient orientation for an annular sector with a near bank
from e to f and an old arc read backwards from b to a. -/
theorem turn_sector (s : Row G S e W f I.reverse b U.reverse a J.reverse) :
    Row G S a U b I f W.reverse e J := by simpa using s.turn

#print axioms quarter
#print axioms back
#print axioms turn
#print axioms reflect
#print axioms turn_sector

end Row
end GNRS.Tiles
