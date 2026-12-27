import Proofs.Combinatorics.GNRSDepthSplice

/-!
# The explicit orders for the three strip operations

Travel along the first sewing path in both descriptions. The
choice of direction on the other path determines whether an
old hole splits in two or acquires a half twist. Starting at
two holes instead produces a single new hole.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

open Disc List
variable {L M N A B C D U O : List V} {x y a b c r : V}

variable {P Q X Y : List V} {R R' H F : Set (List V)} {S T : Set V}
  {G : SimpleGraph V} {d : ℕ}

namespace Strip
variable {E J K : V → V → Prop}

theorem split_order (old : (four a U b M c O r N).Nodup)
    (disk : (four a U b X c O r Y).Nodup)
    (new : Separate (two b M c X.reverse) (two r N a Y.reverse)) :
    Exchange {four a U b M c O r N} {two b M c X.reverse,two r N a Y.reverse}
      (four a U b X c O r Y)
      (pair (segment a U b) (segment c O r))
      (pair (segment b M c) (segment r N a))
      (pair (segment b X c) (segment r Y a)) := by
  have out := double new
  rw [reverse_left,reverse_right] at out
  exact ⟨rectangle old,rectangle disk,out⟩

theorem twist_order (old : (four a U b M c O r N).Nodup)
    (disk : (four a U b X r O.reverse c Y).Nodup)
    (new : (four b M c Y a N.reverse r X.reverse).Nodup) :
    Exchange {four a U b M c O r N} {four b M c Y a N.reverse r X.reverse}
      (four a U b X r O.reverse c Y)
      (pair (segment a U b) (segment c O r))
      (pair (segment b M c) (segment r N a))
      (pair (segment b X r) (segment c Y a)) := by
  have inn := rectangle disk
  rw [reverse_right] at inn
  have out := rectangle new
  rw [reverse_right,reverse_right,swap_pair (A := segment c Y a)] at out
  exact ⟨rectangle old,inn,out⟩

theorem join_order (old : Separate (two a U b M) (two c O r N))
    (disk : (four a U b X c O r Y).Nodup)
    (new : (four b M a Y.reverse r N c X.reverse).Nodup) :
    Exchange {two a U b M,two c O r N} {four b M a Y.reverse r N c X.reverse}
      (four a U b X c O r Y)
      (pair (segment a U b) (segment c O r))
      (pair (segment b M a) (segment r N c))
      (pair (segment b X c) (segment r Y a)) := by
  have out := rectangle new
  rw [reverse_left,reverse_right,swap_pair (A := segment r Y a)] at out
  exact ⟨double old,rectangle disk,out⟩

theorem Exchange.attach_at [Finite V] (h : Exchange R R' L (pair A C) J K)
    {I I' : Set (List V)} (B : Surface S I d) (D : Disc.Patch G T L F)
    (paths : Banks A C) (meet : S ∩ T = nodes A ∪ nodes C)
    (other : ∀ x y, Rim H x y → x ∉ T) (input : I = R ∪ H) (output : I' = R' ∪ H) :
    ∃ C : Surface (S ∪ T) I' (d+1),
      ∀ x y, C.Edge x y ↔ B.Edge x y ∨ Side (polygons F) x y := by
  obtain ⟨C,m⟩ := h.attach paths meet other (B.reindex input) D
  exact ⟨C.reindex output.symm,m⟩

#print axioms split_order
#print axioms twist_order
#print axioms join_order
#print axioms Exchange.attach_at

end Strip
end GNRS.Depth
