import Proofs.Combinatorics.GNRSExtendMix
import Proofs.Combinatorics.GNRSDrawSigns

/-!
# Paired sweeps for pairs leaving a cell

Use the independent signs already constructed in `Draw.signs` to
implement the second perturbation in `lem:loc` in
`Papers/gnrs-article.tex`. Half the signed field is a contraction.
Paired sweeps remove the perturbation from the height without losing
its expected absolute difference.
-/

noncomputable section
namespace GNRS.Extend
open Assembly Cells Finset

variable {V ι : Type*} [MetricSpace V] [Fintype V] {h : V → ℝ}

/-- Sweep the two signs around the prescribed height for every
outcome of a random field with Lipschitz constant two. -/
theorem paired_draw (hh : ∀ x y, |h x - h y| ≤ dist x y)
    (Q : Draw V) (hq : ∀ x y i, |Q.f i x - Q.f i y| ≤ 2 * dist x y) :
    ∃ M : Law V, (∀ x y, M.oneMass x - M.oneMass y = h x - h y) ∧
      (∀ x y, M.cost x y ≤ dist x y) ∧
      ∀ x y, Q.variation x y / 2 ≤ M.cost x y := by
  choose L hm hd using fun i => Law.paired h (fun x => Q.f i x / 2)
  have bounds (i : Q.Ω) (x y : V) :
      |Q.f i x - Q.f i y| / 2 ≤ (L i).cost x y ∧ (L i).cost x y ≤ dist x y := by
    rw [hd, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact ⟨le_max_right _ _, max_le (hh x y) (by linarith only [hq x y i])⟩
  refine ⟨Sampling.mixture Q.w Q.pos (fun _ => id) L, ?_, ?_, ?_⟩
  · intro x y
    rw [Law.mixture_oneMass, Law.mixture_oneMass, ← sum_sub_distrib]
    simp only [← mul_sub, hm, ← sum_mul, Q.total, one_mul]
  · intro x y
    rw [Sampling.cost_mixture]
    exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bounds i x y).2 (Q.pos i)).trans_eq
      (by rw [← sum_mul, Q.total, one_mul])
  · intro x y
    rw [Sampling.cost_mixture, Draw.variation_eq, sum_div]
    refine sum_le_sum fun i _ => ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (bounds i x y).1 (Q.pos i)

/-- A pair leaving a cell retains at least half its starting weight
in the resulting nonexpanding height law. -/
theorem out_law [Fintype ι] (hh : ∀ x y, |h x - h y| ≤ dist x y)
    (P : Family V ι) :
    ∃ M : Law V, (∀ x y, M.oneMass x - M.oneMass y = h x - h y) ∧
      (∀ x y, M.cost x y ≤ dist x y) ∧
      ∀ i, ∀ x ∈ P.cell i, ∀ y ∉ P.cell i, P.weight x / 2 ≤ M.cost x y := by
  obtain ⟨Q, _, hq, _, hg⟩ := Draw.signs P
  obtain ⟨M, hm, hu, hl⟩ := paired_draw hh Q hq
  refine ⟨M, hm, hu, ?_⟩
  intro i x hx y hy
  exact (div_le_div_of_nonneg_right (hg i x hx y hy).variation (by norm_num)).trans (hl x y)

#print axioms paired_draw
#print axioms out_law

end GNRS.Extend
