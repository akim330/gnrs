import Proofs.Combinatorics.GNRSJoiningShrink

/-!
# Compressing one cell twice

A cell which has already been compressed is compressed again. The lifts of
the two steps compose. The whole system is compressed with it, and a
central piece of the last graph still gives one of the first graph.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Steiner Function

universe u
variable {V : Type u} [Fintype V] {G H E : SimpleGraph V} {S T Z W K W' K' : Set V}
  {q m t : ℕ} {i : Fin q} {f : Fin q → List V} {cell : Fin q → Set V}
  {net : Fin q → SimpleGraph V} {A : Surface S (Set.range f) m}

omit [Fintype V] in
/-- The compressed graph has no edges off the kept vertices. -/
theorem internal_pressed : internal (pressed E T W K) K = pressed E T W K := by
  ext x y
  exact ⟨fun e => e.1,fun e => ⟨e,e.2.1,e.2.2⟩⟩

/-- The lift from the second compression to the old cell. -/
def Shrink.twice (h : Shrink E T W K) (h' : Shrink (pressed E T W K) K W' K') :
    Press (internal E T) (pressed (pressed E T W K) K W' K') T K' (W ∪ W') :=
  h.press.trans (by
    have p := h'.press
    rwa [internal_pressed] at p)

/-- The system after the second compression, compared with the first one. -/
theorem Base.again (b : Base t G S Z A cell net i W K H)
    (tr : Shrink (pressed (net i) (cell i) W K) K W' K') (rim : nodes (f i) ⊆ K') :
    ∃ P : SimpleGraph V, Disjoint S (Z ∪ (W ∪ W')) ∧
      Surface.System P (Z ∪ (W ∪ W')) A (update cell i K')
        (update net i (pressed (pressed (net i) (cell i) W K) K W' K')) ∧
      Faithful P (Z ∪ (W ∪ W')) (update cell i K')
        (update net i (pressed (pressed (net i) (cell i) W K) K W' K')) ∧
      Supported P (unionCells S (update cell i K') ∪ (Z ∪ (W ∪ W'))) ∧
      NoBiclique P (Z ∪ (W ∪ W')) t ∧ Returns G S P S (Z ∪ (W ∪ W')) := by
  have tr' : Shrink (update net i (pressed (net i) (cell i) W K) i) (update cell i K i) W' K' := by
    rwa [update_self,update_self]
  have n := tr'.base b.sys b.faith b.no b.clean rim
  have sys := n.sys
  have faith := n.faith
  have supp := n.supp
  have back := n.back
  have no := n.no
  have clean := n.clean
  rw [update_self,update_self] at sys faith
  simp only [update_idem,Set.union_assoc] at sys faith supp back no clean
  refine ⟨_,clean,sys,faith,supp,no,b.back.trans back ?_⟩
  exact Set.union_subset_union_right Z Set.subset_union_left

#print axioms internal_pressed
#print axioms Shrink.twice
#print axioms Base.again
end GNRS.Tiles
