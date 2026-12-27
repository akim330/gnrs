import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Eroding a radial cut to fit a prescribed height

See Research/GNRSErosion.md. For one ordered pair, r and t are the two
gaps between an upper envelope H and the desired height h. The row depths
p and q are directed distances to that row's zero set, measured using H.
The new directed distance s uses h. The graph and the variation estimate
are inputs to the finite calculation below.
-/

noncomputable section
namespace GNRS.HeightErosion

/-- Fraction of thresholds α in [2,3] for which the depth p exceeds αr.
At zero gap this exactly retains the old membership, including an
inactive point of depth zero. -/
def fraction (r p : ℝ) : ℝ :=
  if r = 0 then (if 0 < p then 1 else 0) else min 1 (max 0 (p / r - 2))

/-- Both endpoints of the interval matter when bounding the unscaled
loss in rows with a gap small compared with the directed distance. -/
theorem bounds (r p : ℝ) : 0 ≤ fraction r p ∧ fraction r p ≤ 1 := by
  unfold fraction
  split
  · split <;> simp
  · exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

/-- A surviving row has depth at least the upper endpoint of the
surviving threshold interval, times its gap. -/
theorem survived {r p : ℝ} (hr : 0 ≤ r) (h : 0 < fraction r p) :
    0 < p ∧ (2 + fraction r p) * r ≤ p := by
  by_cases z : r = 0
  · subst r
    by_cases hp : 0 < p
    · exact ⟨hp, by simpa using hp.le⟩
    · simp [fraction, hp] at h
  have pos := lt_of_le_of_ne hr (Ne.symm z)
  have active : 0 < p / r - 2 := by
    by_contra! bad
    simp [fraction, z, max_eq_left bad] at h
  have cap : fraction r p ≤ p / r - 2 := by
    simp only [fraction, ite_eq_right z, max_eq_right active.le]
    exact min_le_right _ _
  have bound := (le_div_iff₀ pos).mp (by linarith : 2 + fraction r p ≤ p / r)
  exact ⟨lt_of_lt_of_le (mul_pos (by linarith) pos) bound, bound⟩

/-- When some of the row is absent, clipping at one does not affect
the upper bound for the depth in terms of the fraction. -/
theorem missing {t q : ℝ} (ht : 0 ≤ t) (h : fraction t q < 1) :
    q ≤ (2 + fraction t q) * t := by
  by_cases z : t = 0
  · subst t
    by_cases hq : 0 < q
    · simp [fraction, hq] at h
    · simpa using le_of_not_gt hq
  have pos := lt_of_le_of_ne ht (Ne.symm z)
  have cap : q / t - 2 ≤ fraction t q := by
    unfold fraction at h ⊢
    rw [ite_eq_right z] at h ⊢
    exact le_min (by linarith [le_max_right (0 : ℝ) (q / t - 2),
      (min_lt_iff.mp h).resolve_left (lt_irrefl _)]) (le_max_right _ _)
  exact (div_le_iff₀ pos).mp (by linarith)

/-- Only rows within directed depth 4(t+s) can lose mass. The derivative
bound uses the same scale, independent of the particular row. The two
geometric inequalities come from the old directed triangle inequality
and the fact that H is 1-Lipschitz. -/
theorem loss {r t p q s : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (gap : t - r ≤ s) (depth : p - q ≤ s + r - t)
    (drops : fraction t q < fraction r p) :
    (0 < p ∧ p ≤ 4 * (t + s)) ∧
      (t + s) * (fraction r p - fraction t q) ≤ 4 * s := by
  obtain ⟨lo, _⟩ := bounds t q
  obtain ⟨_, hi⟩ := bounds r p
  obtain ⟨hp, left⟩ := survived hr (lo.trans_lt drops)
  have right := missing ht (drops.trans_le hi)
  -- Eliminating r first shows that all contributing rows are local.
  have qr := mul_le_mul_of_nonneg_right (drops.le.trans hi) ht
  have pr := mul_nonneg (lo.trans drops.le) hr
  refine ⟨⟨hp, by linarith⟩, ?_⟩
  -- Multiply the gap bound by the positive threshold slope. This
  -- works even when the difference t-r is negative.
  have shift := mul_le_mul_of_nonneg_left gap (lo.trans drops.le)
  have small := mul_le_mul_of_nonneg_right hi hs
  have other := mul_nonneg lo hs
  linarith

variable {I : Type*} [Fintype I]

/-- The directed variation hypothesis bounds the *union* of rows whose
positive depth is at most a given radius. Zero-depth rows never drop.
Summing gives a bound proportional to the new directed distance s,
including the zero case, when the ascent must be exact. -/
theorem total (w p q : I → ℝ) (r t s K : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (hs : 0 ≤ s) (hK : 0 ≤ K)
    (gap : t - r ≤ s) (depth : ∀ i, p i - q i ≤ s + r - t)
    (variation : ∀ R : ℝ, 0 ≤ R →
      (∑ i, if 0 < p i ∧ p i ≤ R then w i else 0) ≤ K * R) :
    (∑ i, w i * max (fraction r (p i) - fraction t (q i)) 0) ≤ 16 * K * s := by
  by_cases zero : t + s = 0
  · -- A positive drop would require a strictly positive depth at most zero.
    have vanish (i : I) : fraction r (p i) - fraction t (q i) ≤ 0 := by
      by_contra! h
      obtain ⟨⟨a, b⟩, _⟩ := loss hr ht hs gap (depth i) (sub_pos.mp h)
      linarith
    simp only [fun i => max_eq_right (vanish i), mul_zero, Finset.sum_const_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hK) hs
  have pos := lt_of_le_of_ne (add_nonneg ht hs) (Ne.symm zero)
  apply le_of_mul_le_mul_left _ pos
  calc
    _ ≤ 4 * s * (∑ i, if 0 < p i ∧ p i ≤ 4 * (t + s) then w i else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rcases lt_or_ge (fraction t (q i)) (fraction r (p i)) with h | h
      · obtain ⟨active, bound⟩ := loss hr ht hs gap (depth i) h
        rw [ite_eq_left active, max_eq_left (sub_nonneg.mpr h.le), mul_left_comm,
          mul_comm (4 * s)]
        exact mul_le_mul_of_nonneg_left bound (hw i)
      · rw [max_eq_right (sub_nonpos.mpr h), mul_zero, mul_zero]
        exact mul_nonneg (mul_nonneg (by norm_num) hs) (by split <;> simp [hw])
    _ ≤ 4 * s * (K * (4 * (t + s))) :=
      mul_le_mul_of_nonneg_left (variation _ (by linarith)) (by linarith)
    _ = _ := by ring

end GNRS.HeightErosion

#print axioms GNRS.HeightErosion.bounds
#print axioms GNRS.HeightErosion.survived
#print axioms GNRS.HeightErosion.missing
#print axioms GNRS.HeightErosion.loss
#print axioms GNRS.HeightErosion.total
