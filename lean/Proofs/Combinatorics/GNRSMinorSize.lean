import Proofs.Combinatorics.GNRSProblem

/-!
# Counting selected branches in a clique model

Both the geodesic deletion argument and the vortex argument select
subfamilies of the original branch sets. An embedding of the vertex
indices selects the branches, with no condition on the numbering of
the original model.
-/

noncomputable section
namespace GNRS.Problem.Minor
open SimpleGraph

variable {V W U : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}

/-- A nonempty connected branch is needed also for an isolated
vertex. Distinct branches have distinct representatives. -/
theorem card_le [Finite V] (hm : Minor H G) : Nat.card W ≤ Nat.card V := by
  obtain ⟨B,hc,hd,_⟩ := hm
  have meet (i : W) : ∃ x, x ∈ B i := by
    obtain ⟨x,hx⟩ := (hc i).nonempty
    exact ⟨x,hx⟩
  choose f hf using meet
  apply Nat.card_le_card_of_injective f
  intro i j he
  by_contra ne
  exact Set.disjoint_left.mp (hd i j ne) (hf i) (he.symm ▸ hf j)

/-- Restrict a complete model to any injectively indexed subfamily. -/
theorem restrict (hm : Minor (⊤ : SimpleGraph W) G) (g : U → W)
    (hg : Function.Injective g) : Minor (⊤ : SimpleGraph U) G := by
  obtain ⟨B,hc,hd,ht⟩ := hm
  exact ⟨B ∘ g, fun i => hc (g i), fun _ _ ne => hd _ _ (hg.ne ne),
    fun _ _ e => ht _ _ ((top_adj _ _).mpr (hg.ne e.ne))⟩

/-- Excluding the numbered clique bounds every other finite indexing
of a clique model. Use Mathlib's finite cardinal embedding criterion. -/
theorem card_lt (hm : Minor (⊤ : SimpleGraph W) G) [Finite W]
    (ex : ¬ Minor (⊤ : SimpleGraph (Fin k)) G) : Nat.card W < k := by
  let := Fintype.ofFinite W
  by_contra! h
  rw [Nat.card_eq_fintype_card] at h
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card W by simpa using h)
  exact ex (hm.restrict g g.injective)

/-- A larger excluded order is always admissible. -/
theorem exclude_larger {r : ℕ} (ex : ¬ Minor (⊤ : SimpleGraph (Fin k)) G)
    (le : k ≤ r) : ¬ Minor (⊤ : SimpleGraph (Fin r)) G :=
  fun m => ex (m.restrict (Fin.castLEEmb le) (Fin.castLEEmb le).injective)

#print axioms card_le
#print axioms restrict
#print axioms card_lt
#print axioms exclude_larger

end GNRS.Problem.Minor
