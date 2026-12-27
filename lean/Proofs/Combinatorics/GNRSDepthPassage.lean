import Proofs.Combinatorics.GNRSDepthBanksVisible

/-!
# Transporting a society through a strip

Allow any number of passive cells elsewhere. The two remaining
holes from an untwisted strip can still form a single society.
A further strip can then join them into a handle.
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

variable {K Z : Set V} {P₀ : SimpleGraph V}
namespace Surface
open Strip

/-- The enlarged drawing, its new contact with the survivors, and
the exact edge guarantee on the residual graph. -/
structure Passage (A : Surface S R d) (K : Set V) (G : SimpleGraph V)
    (H R' : Set (List V)) (T Z : Set V) where
  surf : Surface (S ∪ T) (R' ∪ H) (d+1)
  window : Window (S ∪ T) (survivors K T R') R' H
  step : Advance A K G surf (survivors K T R') Z (residual G K T Z R')

variable [Finite V]

theorem open_two (A : Surface S ({four a U b M c O r N} ∪ H) d)
    (w : Window S K {four a U b M c O r N} H)
    (patch : Disc.Patch P₀ T (four a U b X c O r Y) F)
    (fit : BanksFit K T Z (flanks b X c r Y a) G P₀)
    (sub : T ⊆ K) (nd : (four a U b M c O r N).Nodup)
    (meet : T ∩ nodes (four a U b M c O r N) =
      nodes (segment a U b) ∪ nodes (segment c O r))
    (first : 0 < M.length + X.length) (second : 0 < N.length + Y.length) :
    Separate (two b M c X.reverse) (two r N a Y.reverse) ∧
      Nonempty (Passage A K G H {two b M c X.reverse,two r N a Y.reverse} T Z) := by
  rw [← exposed_one] at meet
  have m := Margin.of_arcs sub meet old_one (split_nodes (X := X) (Y := Y))
    (flat_sub.trans patch.inside)
  obtain ⟨sep,B,sides⟩ := (A.reindex Set.singleton_union).split_strip patch nd
    ((w.inter sub).trans meet) (fun x y e h => w.off _ _ e (sub h)) first second
  refine ⟨sep,⟨⟨B.reindex (by rw [Set.insert_union,Set.singleton_union]),m.window w,?_⟩⟩⟩
  exact fit.advance w m (by rw [split_nodes]; exact Set.subset_union_left) patch sides

theorem open_twist (A : Surface S ({four a U b M c O r N} ∪ H) d)
    (w : Window S K {four a U b M c O r N} H)
    (patch : Disc.Patch P₀ T (four a U b X r O.reverse c Y) F)
    (fit : BanksFit K T Z (flanks b X r c Y a) G P₀)
    (sub : T ⊆ K) (nd : (four a U b M c O r N).Nodup)
    (meet : T ∩ nodes (four a U b M c O r N) =
      nodes (segment a U b) ∪ nodes (segment c O r)) :
    (four b M c Y a N.reverse r X.reverse).Nodup ∧
      Nonempty (Passage A K G H {four b M c Y a N.reverse r X.reverse} T Z) := by
  rw [← exposed_one] at meet
  have m := Margin.of_arcs sub meet old_one (twist_nodes (X := X) (Y := Y))
    (twist_sub.trans patch.inside)
  obtain ⟨ok,B,sides⟩ := (A.reindex Set.singleton_union).crosscap patch nd
    ((w.inter sub).trans meet) (fun x y e h => w.off _ _ e (sub h))
  refine ⟨ok,⟨⟨B.reindex Set.singleton_union.symm,m.window w,?_⟩⟩⟩
  exact fit.advance w m (by rw [twist_nodes]; exact Set.subset_union_left) patch sides

theorem open_handle (A : Surface S ({two a U b M,two c O r N} ∪ H) d)
    (w : Window S K {two a U b M,two c O r N} H)
    (patch : Disc.Patch P₀ T (four a U b X c O r Y) F)
    (fit : BanksFit K T Z (flanks b X c r Y a) G P₀)
    (sub : T ⊆ K) (sep : Separate (two a U b M) (two c O r N))
    (meet : T ∩ (nodes (two a U b M) ∪ nodes (two c O r N)) =
      nodes (segment a U b) ∪ nodes (segment c O r)) :
    (four b M a Y.reverse r N c X.reverse).Nodup ∧
      Nonempty (Passage A K G H {four b M a Y.reverse r N c X.reverse} T Z) := by
  rw [← exposed_two] at meet
  have m := Margin.of_arcs sub meet old_two (join_nodes (X := X) (Y := Y))
    (flat_sub.trans patch.inside)
  obtain ⟨ok,B,sides⟩ := (A.reindex (by rw [Set.insert_union,Set.singleton_union])).handle
    patch sep ((w.inter sub).trans meet) (fun x y e h => w.off _ _ e (sub h))
  refine ⟨ok,⟨⟨B.reindex Set.singleton_union.symm,m.window w,?_⟩⟩⟩
  exact fit.advance w m (by rw [join_nodes]; exact Set.subset_union_left) patch sides

#print axioms Passage
#print axioms open_two
#print axioms open_twist
#print axioms open_handle

end Surface
end GNRS.Depth
