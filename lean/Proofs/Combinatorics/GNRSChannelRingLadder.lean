module

public import Proofs.Combinatorics.GNRSChannelRingRails
public import Proofs.Combinatorics.GNRSTilesLadder
public import Proofs.Combinatorics.GNRSTilesDisk

/-!
# Tight rails in a strip tile

The seams are the two entire horizontal sides of the rectangle.
Any distinct interior bars supply the paths. In particular the
bar indices may be read in either order.
-/

@[expose] public section

namespace GNRS.Tiles.Ladder
open SimpleGraph Set Disc List
open GNRS.Strip (Corners)

variable {V : Type*} {G : SimpleGraph V} {S : Set V} {c : Corners V}
  {l r d : ℕ} {pin : Bool → ℕ → V} {bar : ℕ → Set V}

/-- A selected list of interior bars, with the original indices
and the original support of each retained bar. -/
theorem rails (h : Ladder G S c l r pin bar) (p : ℕ → ℕ)
    (valid : ∀ i ≤ d, l < p i ∧ p i < r)
    (inj : ∀ i ≤ d, ∀ j ≤ d, i ≠ j → p i ≠ p j) :
    ∃ A : Rails (tile G S c.rim) S
      (nodes (Depth.segment c.a c.U c.b)) (nodes (Depth.segment c.c c.O c.r)) d
      (pin true ∘ p) (pin false ∘ p),
      A.TightL ∧ A.TightR ∧ ∀ i ≤ d, nodes (A.path i) ⊆ bar (p i) := by
  let L := nodes (Depth.segment c.a c.U c.b)
  let R := nodes (Depth.segment c.c c.O c.r)
  have seam : L ∪ R ⊆ nodes c.rim := by
    rw [c.rim_nodes]
    exact subset_union_left
  have sep : Disjoint L R := by
    have n : (Depth.segment c.a c.U c.b ++
        (c.W ++ Depth.segment c.c c.O c.r ++ c.N)).Nodup := by
      simpa [Corners.rim,Depth.Strip.four,Depth.segment] using h.frame.nd
    exact Set.disjoint_left.mpr (fun _ m t => n.disjoint m
      (List.mem_append_left _ (List.mem_append_right _ t)))
  have lpin (i) (hi : i ≤ d) : pin true (p i) ∈ L :=
    List.mem_cons_of_mem _ (List.mem_append_left _ (h.high _ (valid i hi).1 (valid i hi).2))
  have rpin (i) (hi : i ≤ d) : pin false (p i) ∈ R :=
    List.mem_cons_of_mem _ (List.mem_append_left _ (h.low _ (valid i hi).1 (valid i hi).2))
  have thread (i) (hi : i ≤ d) := h.thread _ (valid i hi).1 (valid i hi).2
  have step (i) (hi : i ≤ d) :
      ∃ P, Line (tile G S c.rim) (pin true (p i)) (pin false (p i)) P ∧
        nodes P ⊆ bar (p i) := by
    obtain ⟨P,a,b,_⟩ := h.line (valid i hi).1 (valid i hi).2
    have sub := b.trans (thread i hi).sub
    exact ⟨_,⟨a.first,a.last,a.chain.imp_of_mem_imp
      (fun _ _ u v e => .inl ⟨e,sub u,sub v⟩),a.nd⟩,b⟩
  choose! P line sub using step
  refine ⟨⟨P,(subset_union_left.trans seam).trans h.frame.inside,
    (subset_union_right.trans seam).trans h.frame.inside,sep,lpin,rpin,line,
    fun i hi => (sub i hi).trans (thread i hi).sub,?_⟩,?_,?_,sub⟩
  · intro i hi j hj ne
    exact (h.distinct (valid i hi).1 (valid i hi).2 (valid j hj).1 (valid j hj).2
      (inj i hi j hj ne)).mono (sub i hi) (sub j hj)
  · intro i hi z m lz
    exact ((thread i hi).ends z (sub i hi m) (seam (.inl lz))).resolve_right
      fun e => Set.disjoint_left.mp sep lz (e.symm ▸ rpin _ hi)
  intro i hi z m rz
  exact ((thread i hi).ends z (sub i hi m) (seam (.inr rz))).resolve_left
    fun e => Set.disjoint_left.mp sep (e.symm ▸ lpin _ hi) rz
end GNRS.Tiles.Ladder
