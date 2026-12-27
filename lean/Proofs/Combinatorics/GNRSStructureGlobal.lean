module

public import Proofs.Combinatorics.GNRSStructureSide

/-!
# The global excluded-clique decomposition from a local construction

The local theorem may assume a connected host and a prescribed
well-linked set of arbitrarily large fixed size. It has only to find
one central piece. Neither a tree nor an exact prescribed clique in
that piece is required. All sizes are fixed before the instance.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Structure
open SimpleGraph Problem

universe u

/-- If a local constructor is available for every large enough
request, use it only inside induced regions where no split exists.
This proves the full structure statement at this excluded order. -/
theorem from_local {t m q a g p w : ℕ}
    (build : ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {X : Set V},
      G.Connected → ¬ Minor (⊤ : SimpleGraph (Fin t)) G →
      Grid.WellLinked G X → m ≤ X.ncard →
      ∃ B H, LocalPiece G Set.univ X q a g p w B H) :
    StructureAt.{u} t := by
  let k := max m (2*q + 1)
  have spare : 2*q < k := Nat.lt_of_succ_le (le_max_right _ _)
  have enough : m ≤ k := le_max_left _ _
  refine ⟨k,a + 2*k,g,p,w,?_⟩
  intro V _ G conn ex
  let Good := Admissible (V := V) (a + 2*k) g p w
  have small : ∀ B : Set V, B.ncard ≤ 2*k → Good B ⊤ :=
    fun _ b => trivial_bag (b.trans (Nat.le_add_left _ _))
  have solve (W X : Set V) (h : Large G W X k) : ∃ B H, Center G W X k Good B H := by
    have excluded : ¬ Minor (⊤ : SimpleGraph (Fin t)) (G.induce W) :=
      fun model => ex (model.injective_map Subtype.val Subtype.val_injective (fun _ _ e => e))
    obtain ⟨_,_,localPiece⟩ := build h.connected excluded h.induced
      (h.request_size.symm ▸ enough)
    obtain ⟨B,H,b⟩ := localPiece.lift
    exact ⟨_,_,b.center h spare⟩
  obtain ⟨T⟩ := global_tree conn (by omega : 0 < k) small solve
  exact ⟨_,T.decomposition,T.pieces,fun i =>
    Admissible.piece (T.piece_good i : Admissible _ _ _ _ _ _)⟩

end GNRS.Structure
