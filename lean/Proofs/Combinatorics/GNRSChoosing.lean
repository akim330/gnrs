import Proofs.Combinatorics.GNRSSelectedCenters

/-!
# Descending selection for the GNRS changing-lengths construction

In §3 of `Research/GNRSChangingLengths.md`, (4) and (5) define a demand's
selection using the very centers being chosen. Every weight in either
sum is at a radius strictly greater than `M * d`. This makes it possible
to solve the equations in decreasing order of the occupied levels.

The experiment and the two finite lists of indices stay fixed throughout.
Demands at level `r` are represented by their center and length. Two demands
with the same pair have identical tests. For different lengths at one center,
we test each length separately before taking the union of selected centers.
-/

namespace GNRS.Windows.SelectedCenters

open Finset RecordBlocks

variable {X Ω : Type*} [PseudoMetricSpace X]

/-- Changing profiles at radii at most `M * d` cannot change the decision
for `(x,d)`. In particular this applies to the entire intermediate sum
in (4), which need not be restricted to available levels. -/
theorem chosen_congr {levels tests : Finset ℕ} {M J H a A κ d : ℝ}
    {E : ℕ → ℕ → Experiment X Ω} {o x : X} {V : Set X} {ψ φ : ℕ → X → ℝ}
    (h : ∀ j ∈ levels, M * d < scale j → ψ j x = φ j x) :
    chosen levels tests M J H (mark E ψ o V a A κ x d) ↔
      chosen levels tests M J H (mark E φ o V a A κ x d) := by
  unfold chosen
  dsimp only [mark]
  apply iff_of_eq
  apply congrArg (· < (1 : ℝ))
  apply sum_congr
  · -- A potential paying level sees exactly the same intermediate weights.
    apply filter_congr
    intro j hj
    apply and_congr_right
    intro hfar
    rw [h j hj hfar]
    apply and_congr_right
    intro _
    apply iff_of_eq
    apply congrArg (· ≤ H)
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hi', hfar', _⟩ := mem_filter.mp hi
    exact h i hi' hfar'
  · -- Its own weight determines both the multiplier and the test band.
    intro j hj
    obtain ⟨hj', hfar, _⟩ := mem_filter.mp hj
    rw [h j hj' hfar]

omit [PseudoMetricSpace X] in
/-- Solve a finite system by filling in the least remaining coordinate last.
The rule `F` stays fixed, so it may refer to the full list of levels even as
the set of equations required in the induction hypothesis shrinks. -/
private theorem descending (levels : Finset ℕ) (F : ℕ → (ℕ → Set X) → Set X)
    (hF : ∀ r ∈ levels, ∀ C D, (∀ j, r < j → C j = D j) → F r C = F r D) :
    ∃ C : ℕ → Set X, ∀ r ∈ levels, C r = F r C := by
  induction levels using Finset.induction_on_min with
  | empty => exact ⟨fun _ => ∅, by simp⟩
  | insert r S hmin ih =>
    obtain ⟨C, hC⟩ := ih (fun j hj => hF j (mem_insert_of_mem hj))
    let D := Function.update C r (F r C)
    have hsame (j : ℕ) (hj : r < j) : C j = D j :=
      (Function.update_of_ne hj.ne' _ _).symm
    refine ⟨D, fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl | hj'
    · exact (Function.update_self _ _ _).trans (hF j hj C D hsame)
    · -- Every old equation uses coordinates above the new minimum.
      exact (hsame j (hmin j hj')).symm.trans ((hC j hj').trans
        (hF j hj C D fun k hk => hsame k ((hmin j hj').trans hk)))

/-- Equations (4) and (5) hold simultaneously for all occupied levels.
Only the lower bound of the dyadic range is needed for this construction.
An empty demand list at a level forces its selected set to be empty. -/
theorem exists_centers (levels tests : Finset ℕ) (M J H : ℝ)
    (E : ℕ → ℕ → Experiment X Ω) (o : X) (V : Set X) (a A b κ : ℝ)
    (demands : ℕ → Set (X × ℝ)) (hM : 1 ≤ M)
    (hscale : ∀ r ∈ levels, ∀ x d, (x, d) ∈ demands r → scale r ≤ d) :
    ∃ centers : ℕ → Set X, ∀ r ∈ levels, ∀ x, x ∈ centers r ↔
      ∃ d, (x, d) ∈ demands r ∧
        chosen levels tests M J H (mark E (cutoff centers b) o V a A κ x d) := by
  let F (r : ℕ) (C : ℕ → Set X) : Set X :=
    {x | ∃ d, (x, d) ∈ demands r ∧
      chosen levels tests M J H (mark E (cutoff C b) o V a A κ x d)}
  suffices ∃ C : ℕ → Set X, ∀ r ∈ levels, C r = F r C by
    obtain ⟨C, hC⟩ := this
    exact ⟨C, fun r hr x => Set.ext_iff.mp (hC r hr) x⟩
  apply descending
  intro r hr C D hsame
  ext x
  apply exists_congr
  intro d
  apply and_congr_right
  intro hd
  apply chosen_congr
  intro j _ hfar
  -- Even at M = 1 and d = scale r the strict inequality in (4)
  -- prevents a test from referring to its own level.
  have hlo := hscale r hr x d hd
  have hrd := hlo.trans (le_mul_of_one_le_left ((scale_pos r).le.trans hlo) hM)
  have hlt : r < j := by
    by_contra! hj
    have hle : scale j ≤ scale r := pow_le_pow_right₀ (by norm_num) hj
    exact hfar.not_ge (hle.trans hrd)
  unfold cutoff
  rw [hsame j hlt]

#print axioms chosen_congr
#print axioms descending
#print axioms exists_centers

end GNRS.Windows.SelectedCenters
