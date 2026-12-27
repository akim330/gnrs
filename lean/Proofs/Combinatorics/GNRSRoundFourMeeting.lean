import Proofs.Combinatorics.GNRSRoundFourCuts

/-!
# Intersections in a quadrisection

Two consecutive sheets share exactly the intervening radial
path. Opposite sheets have empty intersection. Both assertions
include every vertex on either old boundary.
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

variable {e f g h : V} {I J R T : List V}

omit [Fintype V] in
lemma adjacent_inter (nd : (four a U b M c N d W).Nodup)
    (p : x ∈ nodes (Depth.segment a U b)) (q : x ∈ nodes (Depth.segment b M c)) :
    x = b := by
  have r : ((a :: U) ++ (Depth.segment b M c ++ (N ++ d :: W))).Nodup := by
    simpa [Depth.segment,four] using nd
  by_contra off
  have top : x ∈ a :: U := by simpa [Depth.segment,off] using p
  exact (List.nodup_append'.mp r).2.2 top (List.mem_append_left _ (mem_nodes.mp q))

omit [Fintype V] in
lemma opposite_inter (nd : (four a U b M c N d W).Nodup) :
    Disjoint (nodes (Depth.segment a U b)) (nodes (Depth.segment c N d)) := by
  have r : ((Depth.segment a U b ++ M) ++ (Depth.segment c N d ++ W)).Nodup := by
    simpa [Depth.segment,four] using nd
  exact Set.disjoint_left.mpr fun _ p q => (List.nodup_append'.mp r).2.2
    (List.mem_append_left _ (mem_nodes.mp p)) (List.mem_append_left _ (mem_nodes.mp q))

namespace Sectors
variable (w : C.Sectors H a b c d e f g h U M N W X I J Y P Q R T)
include w

lemma opposite_arrows : Disjoint w.cut.sheet.arrows w.roll.roll.cut.sheet.arrows := by
  have r := w.four_cover
  have t : C.Four H w.cut.sheet w.roll.roll.cut.sheet w.roll.cut.sheet
      w.roll.roll.roll.cut.sheet := by
    intro i j u v e
    rw [r u v e]
    ring
  exact t.apart

/-- The radial interiors of one sector are off the two circuits. -/
private lemma off_rims (z : x ∈ nodes P ∪ nodes Q) (m : x ∈ w.roll.roll.cut.sheet.face) :
    False := by
  have off : x ∉ nodes L ∪ H.face := z.elim (fun n => (w.first.inside n).2)
    (fun n => (w.second.inside n).2)
  have n : x ∈ w.cut.sheet.face :=
    w.cut.sheet.rim (by rw [← mem_nodes,Cuts.nodes_quad]; exact .inr z)
  have u := w.roll.roll.cut.sheet.disjoint_contact w.cut.sheet w.opposite_arrows.symm m n
  rw [← mem_nodes,Cuts.nodes_quad] at u
  rcases u with (u|u)|(u|u)
  · exact off (.inl (w.roll.roll.cut.upper u))
  · exact off (.inr (H.rim (w.roll.roll.cut.lower u)))
  · exact z.elim (fun l => Set.disjoint_left.mp w.pr l u) (fun l => Set.disjoint_left.mp w.qr l u)
  exact z.elim (fun l => Set.disjoint_left.mp w.tp u l) (fun l => Set.disjoint_left.mp w.qt l u)

theorem opposite : Disjoint w.cut.sheet.face w.roll.roll.cut.sheet.face := by
  apply Set.disjoint_left.mpr
  intro x l r
  have m := w.cut.sheet.disjoint_contact w.roll.roll.cut.sheet w.opposite_arrows l r
  rw [← mem_nodes,Cuts.nodes_quad] at m
  rcases m with (m|m)|m
  · have t := (w.roll.roll.cut.top_meet w.roll.roll.split).subset ⟨r,w.cut.upper m⟩
    exact Set.disjoint_left.mp (opposite_inter (w.outer.nodup_iff.mp C.circuit.nd)) m t
  · have t := (w.roll.roll.cut.bottom_meet w.roll.roll.split).subset ⟨r,H.rim (w.cut.lower m)⟩
    exact Set.disjoint_left.mp (opposite_inter (w.inner.nodup_iff.mp H.circuit.nd)) m t
  exact w.off_rims m r

theorem meet :
    w.cut.sheet.face ∩ w.roll.cut.sheet.face = nodes (Depth.segment b Q f) := by
  refine Set.Subset.antisymm ?_ ?_
  · intro x m
    have r := (w.four_cover.meet.subset m).1
    rw [Cuts.nodes_quad] at r
    rcases r with (r|r)|(r|r)
    · have t := (w.roll.cut.top_meet w.roll.split).subset ⟨m.2,w.cut.upper r⟩
      have z := adjacent_inter (w.outer.nodup_iff.mp C.circuit.nd) r t
      simp [z,Depth.segment]
    · have t := (w.roll.cut.bottom_meet w.roll.split).subset ⟨m.2,H.rim (w.cut.lower r)⟩
      have z := adjacent_inter (w.inner.nodup_iff.mp H.circuit.nd) r t
      simp [z,Depth.segment]
    · have k := w.roll.roll.roll.cut.sheet.rim (x := x) (by
        rw [← mem_nodes,Cuts.nodes_quad]
        exact .inr (.inr r))
      exact (Set.disjoint_left.mp w.roll.opposite m.2 k).elim
    simp [Depth.segment,mem_nodes.mp r]
  rw [w.four_cover.meet,Cuts.nodes_quad,Cuts.nodes_quad]
  intro x m
  simp [Depth.segment] at m ⊢
  tauto

#print axioms adjacent_inter
#print axioms opposite_inter
#print axioms opposite_arrows
#print axioms opposite
#print axioms meet

end Sectors
end Sheet
end GNRS.Round
