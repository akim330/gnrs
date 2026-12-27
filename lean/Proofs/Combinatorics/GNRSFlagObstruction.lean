import Proofs.Combinatorics.GNRSFlagSelect
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Two obstructions to a planar complement

Mathlib supplies the edge counts by
`SimpleGraph.card_edgeFinset_top_eq_card_choose_two` and
`SimpleGraph.encard_edgeSet_completeBipartiteGraph`. Apply the
boundary bounds to the five-vertex complete graph and the complete
bipartite graph on two triples.
-/

noncomputable section
namespace GNRS.Vortex.FlagMap
open SimpleGraph Sum

variable {W I : Type*} [Finite W] [Finite I] {G : SimpleGraph W}
  (D : FlagMap G I) (R : Set (Sym2 W))

lemma five_neighbors (i : Fin 5) :
    ∃ v w, (⊤ : SimpleGraph (Fin 5)).Adj i v ∧
      (⊤ : SimpleGraph (Fin 5)).Adj i w ∧ v ≠ w := by
  simp only [top_adj]
  by_cases h : i = 0
  · exact ⟨1,2,by omega,by omega,by decide⟩
  by_cases k : i = 1
  · exact ⟨0,2,h,by omega,by decide⟩
  exact ⟨0,1,h,k,by decide⟩

lemma bipartite_neighbors (i : Fin 3 ⊕ Fin 3) :
    ∃ v w, (completeBipartiteGraph (Fin 3) (Fin 3)).Adj i v ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).Adj i w ∧ v ≠ w := by
  cases i with
  | inl x => exact ⟨inr 0,inr 1,by simp,by simp,by decide⟩
  | inr x => exact ⟨inl 0,inl 1,by simp,by simp,by decide⟩

/-- A five-clique would have ten edges and at most nine. -/
theorem no_five (gc : G.Connected) (a : D.Drawn R (⊤ : SimpleGraph (Fin 5))) : False := by
  have count : (⊤ : SimpleGraph (Fin 5)).edgeSet.ncard = 10 := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_edgeSet,
      card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
    decide
  have h := a.edges gc five_neighbors
  rw [count,Nat.card_fin] at h
  omega

/-- Nine edges cannot fit on these six vertices since a boundary
must use at least four sides. -/
theorem no_bipartite (gc : G.Connected)
    (a : D.Drawn R (completeBipartiteGraph (Fin 3) (Fin 3))) : False := by
  have count : (completeBipartiteGraph (Fin 3) (Fin 3)).edgeSet.ncard = 9 := by
    rw [Set.ncard,encard_edgeSet_completeBipartiteGraph]
    simp
  let color : Fin 3 ⊕ Fin 3 → Bool := Sum.elim (fun _ => false) (fun _ => true)
  have h := a.bipartite_edges gc bipartite_neighbors color
    (by rintro (x|x) (y|y) <;> simp [color])
  rw [count,Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_fin] at h
  omega

#print axioms five_neighbors
#print axioms bipartite_neighbors
#print axioms no_five
#print axioms no_bipartite

end GNRS.Vortex.FlagMap
