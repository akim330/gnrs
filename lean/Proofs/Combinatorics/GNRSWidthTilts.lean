import Proofs.Combinatorics.GNRSWidthDeck
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Extending the signed distance fields

On a recording station, distance to the preferred anchor after
projection is a contraction. Mathlib's real-valued extension keeps
the same Lipschitz constant on the whole extended space. Because
it vanishes at that anchor it is also bounded by the diameter.
Unused slots receive the zero field.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset Relation

variable {V : Type*} [PseudoMetricSpace V] {A B : Set V} {π : V → V}
  {H R : V → ℝ} {k m r : ℕ} {M β γ : ℝ} {C : Setup k m r M β γ}

variable {T : Room H}

/-- A family indexed by at most the bag size, padded with zeros. -/
structure Tilts (T : Room H) (A B : Set V) (π : V → V) (k : ℕ) where
  value : Fin k → V → ℝ
  lip : ∀ j x y, |value j x - value j y| ≤ dist x y
  bound : ∀ j x, |value j x| ≤ T.size
  covers : ∀ v ∈ A, ∃ j, ∀ x ∈ B, value j x = dist v (π x)

namespace Station

variable (S : Station dist H R A B π k m M β)
include S

theorem extend_anchor (T : Room H) {v : V} (hv : v ∈ A) :
    ∃ u : V → ℝ, (∀ x y, |u x - u y| ≤ dist x y) ∧
      (∀ x, |u x| ≤ T.size) ∧ (∀ x ∈ B, u x = dist v (π x)) := by
  let f : V → ℝ := fun x => dist v (π x)
  have lip : LipschitzOnWith 1 f B := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq, NNReal.coe_one, one_mul]
    unfold f
    rw [dist_comm v (π x), dist_comm v (π y)]
    exact (abs_dist_sub_le _ _ _).trans (S.project x hx y hy)
  obtain ⟨u, hu, same⟩ := lip.extend_real
  have inc (x y) : |u x - u y| ≤ dist x y := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hu.dist_le_mul x y
  have zero : u v = 0 := by rw [← same (S.sub hv)]; simp [f, S.fixes _ hv]
  refine ⟨u, inc, ?_, fun x hx => (same hx).symm⟩
  intro x
  simpa only [zero, sub_zero] using (inc x v).trans (T.diam x v)

theorem tilts [Fintype V] (T : Room H) : Nonempty (Tilts T A B π k) := by
  have card : Fintype.card A ≤ Fintype.card (Fin k) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact S.size
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le card
  choose g hg bg eg using fun v : A => S.extend_anchor T v.property
  have one (i : Fin k) : ∃ u : V → ℝ, (∀ x y, |u x - u y| ≤ dist x y) ∧
      (∀ x, |u x| ≤ T.size) ∧ ∀ v : A, e v = i → u = g v := by
    by_cases hit : ∃ v, e v = i
    · obtain ⟨v, rfl⟩ := hit
      exact ⟨_, hg v, bg v, fun w eq => congrArg g (e.injective eq).symm⟩
    · refine ⟨0, ?_, ?_, fun v h => (hit ⟨v,h⟩).elim⟩
      · intro x y
        simp [dist_nonneg]
      · intro x
        simpa only [Pi.zero_apply, abs_zero] using T.pos.le
  choose u lip bound set using one
  refine ⟨u, lip, bound, ?_⟩
  intro v hv
  let x : A := ⟨v, hv⟩
  exact ⟨e x, by rw [set _ x rfl]; exact eg x⟩

#print axioms Tilts
#print axioms extend_anchor
#print axioms tilts

end Station
end GNRS.Width
