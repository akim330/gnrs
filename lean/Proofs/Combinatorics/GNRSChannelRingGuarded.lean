import Proofs.Combinatorics.GNRSChannelRingRow
import Proofs.Combinatorics.GNRSChannelRingGuard

/-!
# Attaching tiles with both horizontal sides protected

The only additional geometric check on a new tile is that its
positive-index paths miss both horizontal sides. Agreement on
the shared seams follows from simplicity of the boundary lists.
-/

namespace GNRS.Tiles.Tiled
open SimpleGraph Set Disc List Depth Depth.Strip Flat

variable {V : Type*} {G H : SimpleGraph V}
  {L W U O X Y M : List V} {a b c d e f : V} {S T : Set V} {F : Set (List V)}
  {x y z : ℕ → V} {q k : ℕ}

abbrev Protected (A : Tiled G S a U b W c O d L q k x y) :=
  Guard A.window (nodes (Depth.segment a U b)) (nodes (Depth.segment c O d))

variable [Finite V] {A : Tiled G S a U b W c O d L q k x y}

theorem extend_safe (safe : A.Protected)
    (D : Disc.Patch H T (four b X e M f Y c W.reverse) F)
    (B : Rails (tile H T (four b X e M f Y c W.reverse)) T
      (nodes (Depth.segment c W.reverse b)) (nodes (Depth.segment e M f)) q y z)
    (meet : S ∩ T = nodes (Depth.segment b W c))
    (tight : A.rails.TightR ∨ B.TightL)
    (clear : ∀ i, 0 < i → i ≤ q → Disjoint (nodes (B.path i)) (shores b X e f Y c)) :
    ∃ N : Tiled (G ⊔ tile H T (four b X e M f Y c W.reverse)) (S ∪ T)
        a (U ++ b :: X) e M f (Y ++ c :: O) d L q k x z,
      N.Protected ∧ (A.rails.TightL → N.rails.TightL) ∧ (B.TightR → N.rails.TightR) ∧
      N.window.block = A.window.block ∧ N.window.start = A.window.start ∧
      N.window.stop = A.window.stop ∧ N.window.mid = A.window.mid ∧
      ∀ i ≤ q, A.rails.path i <+: N.rails.path i ∧ B.path i <:+ N.rails.path i ∧
        nodes (N.rails.path i) = nodes (A.rails.path i) ∪ nodes (B.path i) := by
  obtain ⟨N,l,r,bk,st,sp,mi,m⟩ := A.extend D B meet tight
  refine ⟨N,?_,l,r,bk,st,sp,mi,m⟩
  refine Guard.carry (B := B) safe (agree_join A.row D meet)
    shores_join ?_ ?_ clear meet mi (fun i hi => (m i hi).2.2)
  · intro u t
    simp only [mem_nodes,Depth.segment,List.mem_cons,List.mem_append] at t ⊢
    tauto
  intro u t
  simp only [mem_nodes,Depth.segment,List.mem_cons,List.mem_append] at t ⊢
  tauto

/-- In addition to the two boundary circuits, obtain the new
channel with a witness that it runs between these two circuits. -/
theorem close_safe (safe : A.Protected)
    (D : Disc.Patch H T (four b X a L.reverse d Y c W.reverse) F)
    (B : Rails (tile H T (four b X a L.reverse d Y c W.reverse)) T
      (nodes (Depth.segment c W.reverse b)) (nodes (Depth.segment a L.reverse d)) q y x)
    (meet : S ∩ T = nodes (Depth.segment b W c) ∪ nodes (Depth.segment d L a))
    (bottom : 0 < U.length + X.length) (top : 0 < O.length + Y.length)
    (left : B.TightR ∨ A.rails.TightL) (right : A.rails.TightR ∨ B.TightL)
    (clear : ∀ i, 0 < i → i ≤ q → Disjoint (nodes (B.path i)) (shores b X a d Y c)) :
    Ring (G ⊔ tile H T (four b X a L.reverse d Y c W.reverse)) (S ∪ T)
      (two a U b X) (two c O d Y) ∧
    Biconnected (G ⊔ tile H T (four b X a L.reverse d Y c W.reverse)) (S ∪ T) ∧
    ∃ C : Channel (G ⊔ tile H T (four b X a L.reverse d Y c W.reverse)) k q,
      Crossing C (S ∪ T) (nodes (two a U b X)) (nodes (two c O d Y)) ∧
      C.start = A.window.start ∧ C.stop = A.window.stop ∧ C.mid = A.window.mid ∧
      ∀ i ≤ q, nodes (C.wheel i).rim = nodes (A.rails.path i) ∪ nodes (B.path i) ∧
        (∀ j, A.window.block i j <+: (C.wheel i).block j) ∧
        ∃ Z, B.path i = y i :: (Z ++ [x i]) ∧ (A.rails.path i ++ Z) ~r (C.wheel i).rim := by
  obtain ⟨h,g,C,s,t,m,w,j⟩ := A.close D B meet bottom top left right
  refine ⟨h,g,C,?_,s,t,m,j⟩
  refine Guard.close (B := B) safe (agree_close A.row D meet)
    shores_close ?_ ?_ clear meet m w (fun i hi => (j i hi).1)
  · intro u t
    simp only [mem_nodes,Depth.segment,two,List.mem_cons,List.mem_append] at t ⊢
    tauto
  intro u t
  simp only [mem_nodes,Depth.segment,two,List.mem_cons,List.mem_append] at t ⊢
  tauto

#print axioms extend_safe
#print axioms close_safe

end GNRS.Tiles.Tiled
