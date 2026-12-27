import Proofs.Combinatorics.GNRSTilesLinks

/-!
# Biconnectivity along the seams of a tile ring

The endpoints of even the shortest seam are two different
vertices. The overlap need not consist solely of the seam for
this part of the argument.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Set Relation

universe u
variable {V : Type u} {G H K : SimpleGraph V} {S T A B : Set V} {x y z a b c d : V}
  {L M N W U O X Y : List V} {F : Set (List V)}

namespace Biconnected
open Depth.Strip
variable {e f : V}

theorem along (h : Biconnected G S) (D : Disc.Patch H T L F)
    (ne : b ≠ c) (sub : nodes (Depth.segment b W c) ⊆ S ∩ T) :
    Biconnected (G ⊔ tile H T L) (S ∪ T) :=
  h.union (single D) (sub (by simp [Depth.segment])) (sub (by simp [Depth.segment])) ne

theorem extend (h : Biconnected G S) (D : Disc.Patch H T (four b X e M f Y c W.reverse) F)
    (meet : S ∩ T = nodes (Depth.segment b W c)) :
    Biconnected (G ⊔ tile H T (four b X e M f Y c W.reverse)) (S ∪ T) := by
  refine h.along D ?_ meet.symm.subset
  intro eq
  exact (List.nodup_cons.mp D.nd).1 (by simp [eq])

theorem close (h : Biconnected G S) (D : Disc.Patch H T (four b X a L.reverse d Y c W.reverse) F)
    (meet : S ∩ T = nodes (Depth.segment b W c) ∪ nodes (Depth.segment d L a)) :
    Biconnected (G ⊔ tile H T (four b X a L.reverse d Y c W.reverse)) (S ∪ T) := by
  refine h.along D ?_ (Set.subset_union_left.trans meet.symm.subset)
  intro eq
  exact (List.nodup_cons.mp D.nd).1 (by simp [eq])

#print axioms along
#print axioms extend
#print axioms close

end Biconnected
end GNRS.Tiles
