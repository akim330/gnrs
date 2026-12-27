import Proofs.Combinatorics.GNRSChannelRingAppend
import Proofs.Combinatorics.GNRSTilesRing
import Proofs.Combinatorics.GNRSTilesTogether

/-!
# Extending a tiled row with all its horizontal paths

The overlap needed for gluing disk patches is also sufficient
for identifying the paths at a common seam. Keep the designated
window through every extension. The new graph includes the
original labels in both tiles and the edges of their boundaries.
-/

namespace GNRS.Tiles
open SimpleGraph Set Disc List Depth Depth.Strip Flat

variable {V : Type*} {G H : SimpleGraph V}
  {L W U O X Y M : List V} {a b c d e f : V} {S T : Set V} {F : Set (List V)}
  {x y z : ℕ → V} {q k : ℕ}

/-- A row carrying q+1 horizontal paths and k radial columns. -/
structure Tiled (G : SimpleGraph V) (S : Set V)
    (a : V) (U : List V) (b : V) (W : List V)
    (c : V) (O : List V) (d : V) (L : List V)
    (q k : ℕ) (x y : ℕ → V) where
  row : Row G S a U b W c O d L
  robust : Biconnected G S
  rails : Rails G S (nodes (Depth.segment d L a)) (nodes (Depth.segment b W c)) q x y
  window : rails.Window k

namespace Tiled

variable [Finite V]

def single (D : Disc.Patch G S (four a U b W c O d L) F)
    (A : Rails (tile G S (four a U b W c O d L)) S
      (nodes (Depth.segment d L a)) (nodes (Depth.segment b W c)) q x y)
    (B : A.Window k) :
    Tiled (tile G S (four a U b W c O d L)) S a U b W c O d L q k x y :=
  ⟨Row.single D,Biconnected.single D,A,B⟩

variable (A : Tiled G S a U b W c O d L q k x y)

/-- Add a single tile on the right, retaining the original
column window and each rail as a prefix. -/
theorem extend (D : Disc.Patch H T (four b X e M f Y c W.reverse) F)
    (B : Rails (tile H T (four b X e M f Y c W.reverse)) T
      (nodes (Depth.segment c W.reverse b)) (nodes (Depth.segment e M f)) q y z)
    (meet : S ∩ T = nodes (Depth.segment b W c))
    (tight : A.rails.TightR ∨ B.TightL) :
    ∃ N : Tiled (G ⊔ tile H T (four b X e M f Y c W.reverse)) (S ∪ T)
        a (U ++ b :: X) e M f (Y ++ c :: O) d L q k x z,
      (A.rails.TightL → N.rails.TightL) ∧ (B.TightR → N.rails.TightR) ∧
      N.window.block = A.window.block ∧ N.window.start = A.window.start ∧
      N.window.stop = A.window.stop ∧ N.window.mid = A.window.mid ∧
      ∀ i ≤ q, A.rails.path i <+: N.rails.path i ∧ B.path i <:+ N.rails.path i ∧
        nodes (N.rails.path i) = nodes (A.rails.path i) ∪ nodes (B.path i) := by
  have rev : nodes (Depth.segment c W.reverse b) = nodes (Depth.segment b W c) := by
    rw [← Depth.Strip.reverse,nodes_reverse]
  let J := B.adapt le_rfl rev rfl (x' := y) (y' := z) (fun _ _ => rfl) (fun _ _ => rfl)
  have hit : A.rails.TightR ∨ J.TightL :=
    tight.imp_right fun h => Rails.adapt_left h _ _ _ _ _
  obtain ⟨K,N,left,right,h⟩ := A.window.append J meet hit
  exact ⟨⟨A.row.extend D meet,A.robust.extend D meet,K,N⟩,left,
    fun a => right (Rails.adapt_right a _ _ _ _ _),h⟩

/-- Close the row at both seams. The resulting ring contains the
new channel with all original radial paths, and no part of the
channel leaves the support of the ring. -/
theorem close (D : Disc.Patch H T (four b X a L.reverse d Y c W.reverse) F)
    (B : Rails (tile H T (four b X a L.reverse d Y c W.reverse)) T
      (nodes (Depth.segment c W.reverse b)) (nodes (Depth.segment a L.reverse d)) q y x)
    (meet : S ∩ T = nodes (Depth.segment b W c) ∪ nodes (Depth.segment d L a))
    (bottom : 0 < U.length + X.length) (top : 0 < O.length + Y.length)
    (left : B.TightR ∨ A.rails.TightL) (right : A.rails.TightR ∨ B.TightL) :
    Ring (G ⊔ tile H T (four b X a L.reverse d Y c W.reverse)) (S ∪ T)
      (two a U b X) (two c O d Y) ∧
    Biconnected (G ⊔ tile H T (four b X a L.reverse d Y c W.reverse)) (S ∪ T) ∧
    ∃ C : Channel (G ⊔ tile H T (four b X a L.reverse d Y c W.reverse)) k q,
      C.start = A.window.start ∧ C.stop = A.window.stop ∧ C.mid = A.window.mid ∧
      C.band 0 q ⊆ S ∪ T ∧
      ∀ i ≤ q, nodes (C.wheel i).rim = nodes (A.rails.path i) ∪ nodes (B.path i) ∧
        (∀ j, A.window.block i j <+: (C.wheel i).block j) ∧
        ∃ Z, B.path i = y i :: (Z ++ [x i]) ∧ (A.rails.path i ++ Z) ~r (C.wheel i).rim := by
  refine ⟨A.row.close D meet bottom top,A.robust.close D meet,?_⟩
  have l : nodes (Depth.segment c W.reverse b) = nodes (Depth.segment b W c) := by
    rw [← Depth.Strip.reverse,nodes_reverse]
  have r : nodes (Depth.segment a L.reverse d) = nodes (Depth.segment d L a) := by
    rw [← Depth.Strip.reverse,nodes_reverse]
  let J := B.adapt le_rfl l r (x' := y) (y' := x) (fun _ _ => rfl) (fun _ _ => rfl)
  rw [Set.union_comm] at meet
  exact A.window.close J meet (left.imp_left fun h => Rails.adapt_right h _ _ _ _ _)
    (right.imp_right fun h => Rails.adapt_left h _ _ _ _ _)

#print axioms single
#print axioms extend
#print axioms close

end Tiled
end GNRS.Tiles
