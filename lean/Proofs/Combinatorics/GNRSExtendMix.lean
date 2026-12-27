import Proofs.Combinatorics.GNRSExtendData

/-!
# Mixing nonexpanding laws with a common prescribed height

The mixtures in §10 of `Papers/gnrs-article.tex` are finite. At an
ordered pair one may use a single good index, chosen separately for
that pair, to obtain a lower bound for the resulting law.
-/

noncomputable section
namespace GNRS.Extend
open Assembly Finset

variable {V : Type*} {d : V → V → ℝ} {h : V → ℝ}

/-- Fixed positive mass at a single successful index suffices. -/
theorem mix {ι : Type} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (L : ι → Law V) (hm : ∀ i x y, (L i).oneMass x - (L i).oneMass y = h x - h y)
    (hu : ∀ i x y, (L i).cost x y ≤ d x y) :
    ∃ M : Law V, (∀ x y, M.oneMass x - M.oneMass y = h x - h y) ∧
      (∀ x y, M.cost x y ≤ d x y) ∧ ∀ i x y, p i * (L i).cost x y ≤ M.cost x y := by
  refine ⟨Sampling.mixture p hp (fun _ => id) L, ?_, ?_, ?_⟩
  · intro x y
    rw [Law.mixture_oneMass, Law.mixture_oneMass, ← sum_sub_distrib]
    simp only [← mul_sub, hm, ← sum_mul, ht, one_mul]
  · intro x y
    rw [Sampling.cost_mixture]
    apply le_trans (b := ∑ i, p i * d x y)
    · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu i x y) (hp i)
    · rw [← sum_mul, ht, one_mul]
  · intro i x y
    rw [Sampling.cost_mixture]
    exact single_le_sum (f := fun j => p j * (L j).cost x y)
      (fun j _ => mul_nonneg (hp j) ((L j).nonneg x y)) (mem_univ i)

/-- Binary mixture with the exact cost identity, useful for combining
the two different distance functions of a single path. -/
theorem halfway (L M : Law V)
    (hl : ∀ x y, L.oneMass x - L.oneMass y = h x - h y)
    (hm : ∀ x y, M.oneMass x - M.oneMass y = h x - h y) :
    ∃ N : Law V, (∀ x y, N.oneMass x - N.oneMass y = h x - h y) ∧
      ∀ x y, N.cost x y = (L.cost x y + M.cost x y) / 2 := by
  refine ⟨(L.plus M).scale (1/2) (by norm_num), ?_, ?_⟩
  · intro x y
    rw [Law.scale_oneMass, Law.scale_oneMass, Law.plus_oneMass, Law.plus_oneMass]
    linarith only [hl x y, hm x y]
  · intro x y
    rw [Law.scale_cost, Law.plus_cost, one_div, inv_mul_eq_div]

/-- A uniform law indexed by the members of a nonempty finite list. -/
theorem uniform {s : ℕ} (hs : 0 < s) (L : Fin s → Law V)
    (hm : ∀ i x y, (L i).oneMass x - (L i).oneMass y = h x - h y)
    (hu : ∀ i x y, (L i).cost x y ≤ d x y) :
    ∃ M : Law V, (∀ x y, M.oneMass x - M.oneMass y = h x - h y) ∧
      (∀ x y, M.cost x y ≤ d x y) ∧ ∀ i x y, (s : ℝ)⁻¹ * (L i).cost x y ≤ M.cost x y := by
  have hp : (0 : ℝ) < s := by exact_mod_cast hs
  refine mix (fun _ : Fin s => (s : ℝ)⁻¹) (fun _ => (inv_pos.mpr hp).le) ?_ L hm hu
  simp [hp.ne']

#print axioms mix
#print axioms halfway
#print axioms uniform

end GNRS.Extend
