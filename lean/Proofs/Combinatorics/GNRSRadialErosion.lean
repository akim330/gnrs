import Proofs.Combinatorics.GNRSRadialDepth
import Proofs.Combinatorics.GNRSExtendCorrect

/-!
# Erosion with a prescribed height on a test set

This proves the one-endpoint form of Lemma 3.2 in
`Papers/gnrs-article.tex`. The original rows need a directed variation
bound and a lower factor on the test set. Their one-masses do not enter
the construction. The conclusion has the prescribed one-mass differences
and the nonexpansion and lower estimates on the same set.
-/

noncomputable section
namespace GNRS.Trace.Radial
open Assembly Finset

variable {V : Type*} {T : Set V} {d : V → V → ℝ} {H h : V → ℝ}
  {L : Law V} {K β : ℝ} {x y : V}

/-- Sweep each scalar row and compute the ordered loss from the resulting
disagreement and one-masses. -/
theorem sweep_rows [Fintype V] (L : Law V) (f : L.Ω → V → ℝ) :
    ∃ N : Law V,
      (∀ x y, N.cost x y = ∑ i, L.w i * |f i x - f i y|) ∧
      ∀ x y, N.cost x y + (N.oneMass x - N.oneMass y) =
        2 * ∑ i, L.w i * max (f i x - f i y) 0 := by
  obtain ⟨N, hm, hc⟩ := Law.weighted_sweep L.w L.pos f
  refine ⟨N, hc, fun x y => ?_⟩
  rw [hc, hm, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rcases le_total 0 (f i x - f i y) with h | h
  · rw [max_eq_left h, abs_of_nonneg h]
    ring
  · rw [max_eq_right h, abs_of_nonpos h]
    ring

/-- Normalize the erosion bound separately for each ordered pair. -/
lemma normalize {q r s : ℝ} (hK : 0 < K) (le : q + r ≤ 32 * K * s) :
    (1 / (32 * K)) * q + (1 / (32 * K)) * r ≤ s := by
  rw [← mul_add, one_div, inv_mul_eq_div]
  exact (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm s]; exact le)

/-- The additive-error estimate after correcting the one-masses. No
assumption about costs outside T is made. -/
theorem corrected [Fintype V] (geo : Geometry T d H h) (var : DirectedVariation L d H T K)
    (hK : 0 < K) :
    ∃ M : Law V, (∀ x y, M.oneMass x - M.oneMass y = h x - h y) ∧
      ∀ x ∈ T, ∀ y ∈ T, M.cost x y ≤ d x y ∧
        (L.cost x y - 3 * K * ((H x - h x) + (H y - h y))) / (32 * K) ≤ M.cost x y := by
  obtain ⟨N, nc, nm⟩ := sweep_rows L (fun i => eroded T d H h (L.bit i))
  let S := N.scale (1 / (32 * K)) (by positivity)
  have ordered (x : V) (hx : x ∈ T) (y : V) (hy : y ∈ T) :
      S.cost x y + (S.oneMass x - S.oneMass y) ≤ d x y + h x - h y := by
    unfold S
    rw [Law.scale_cost, Law.scale_oneMass, Law.scale_oneMass, ← mul_sub]
    apply normalize hK
    rw [nm]
    linarith only [erosion_drop geo var hK.le hx hy]
  obtain ⟨M, hm, hc⟩ := S.correct h
  refine ⟨M, hm, fun x hx y hy => ?_⟩
  rw [hc]
  constructor
  · -- Both signs of the height correction are paid by the ordered bounds.
    have back := ordered y hy x hx
    rw [S.symm y x, geo.symm y hy x hx] at back
    rw [add_comm, ← le_sub_iff_add_le]
    exact abs_le.mpr ⟨by linarith only [ordered x hx y hy], by linarith only [back]⟩
  · refine le_trans ?_ (le_add_of_nonneg_right (abs_nonneg _))
    unfold S
    rw [Law.scale_cost, nc, one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (erosion_cost geo var hx hy) (by positivity)

/-- The error depends on the sum of the two gaps. Split that sum into
twice the minimum and their absolute difference. The second law pays
for the latter, so one small gap suffices. -/
lemma one_endpoint {r t l u m q : ℝ} (hK : 0 < K) (old : β * l ≤ u)
    (near : min r t ≤ β / (24 * K) * l) (main : (u - 3 * K * (r + t)) / (32 * K) ≤ m)
    (aux : |r / 2 - t / 2| ≤ q) (hm : 0 ≤ m) :
    β / (128 * K) * l ≤ 1 / 2 * (m + q) := by
  have hq := (abs_nonneg _).trans aux
  have hs : r + t ≤ 2 * min r t + 2 * q := by
    rcases le_total r t with ht | ht
    · rw [min_eq_left ht]
      linarith only [(abs_le.mp aux).1]
    · rw [min_eq_right ht]
      linarith only [(abs_le.mp aux).2]
  rw [div_mul_eq_mul_div] at near ⊢
  have small := (le_div_iff₀ (by positivity : 0 < 24 * K)).mp near
  have lower := (div_le_iff₀ (by positivity : 0 < 32 * K)).mp main
  apply (div_le_iff₀ (by positivity : 0 < 128 * K)).mpr
  linarith only [small, lower, old, mul_le_mul_of_nonneg_left hs hK.le,
    mul_nonneg hm hK.le, mul_nonneg hq hK.le]

/-- The gap divided by two is a contraction on the original metric. -/
lemma half_gap (geo : Geometry T d H h) (hx : x ∈ T) (hy : y ∈ T) :
    |(H x - h x) / 2 - (H y - h y) / 2| ≤ d x y := by
  have a := abs_le.mp (geo.high x hx y hy)
  have b := abs_le.mp (geo.low x hx y hy)
  exact abs_le.mpr ⟨by linarith only [a.1, b.2], by linarith only [a.2, b.1]⟩

/-- Erosion on the test set, with the constants of Lemma 3.2. Use the
same law for all pairs, including both possible orders of the gaps. -/
theorem erosion [Fintype V] (geo : Geometry T d H h)
    (var : DirectedVariation L d H T K) (hK : 0 < K)
    (lower : ∀ x ∈ T, ∀ y ∈ T, β * d x y ≤ L.cost x y) :
    ∃ M : Law V, (∀ x y, M.oneMass x - M.oneMass y = h x - h y) ∧
      (∀ x ∈ T, ∀ y ∈ T, M.cost x y ≤ d x y) ∧
      ∀ x ∈ T, ∀ y ∈ T, min (H x - h x) (H y - h y) ≤ β / (24 * K) * d x y →
        β / (128 * K) * d x y ≤ M.cost x y := by
  obtain ⟨M, hm, main⟩ := corrected geo var hK
  obtain ⟨N, hn, aux⟩ := Law.paired h (fun v => (H v - h v) / 2)
  refine ⟨(M.plus N).scale (1 / 2) (by norm_num), ?_, ?_, ?_⟩
  · intro x y
    rw [Law.scale_oneMass, Law.scale_oneMass, Law.plus_oneMass, Law.plus_oneMass]
    linarith only [hm x y, hn x y]
  · intro x hx y hy
    rw [Law.scale_cost, Law.plus_cost, aux]
    have le := max_le (geo.low x hx y hy) (half_gap geo hx hy)
    linarith only [le, (main x hx y hy).1]
  · intro x hx y hy near
    rw [Law.scale_cost, Law.plus_cost, aux]
    refine one_endpoint hK (lower x hx y hy) near (main x hx y hy).2 (le_max_right _ _) ?_
    exact sum_nonneg (fun i _ => by split <;> first | exact le_rfl | exact M.pos i)

#print axioms sweep_rows
#print axioms normalize
#print axioms corrected
#print axioms one_endpoint
#print axioms half_gap
#print axioms erosion

end GNRS.Trace.Radial
