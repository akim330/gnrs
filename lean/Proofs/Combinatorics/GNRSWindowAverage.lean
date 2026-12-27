import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-!
# Integrating a fixed-radius window over its centers

In §5 of `Research/GNRSChangingLengths.md`, the radius in (12) is fixed
once the scale and bin are fixed.  For a given source point `s`, the centers
whose windows contain `s` form an interval of length twice the radius.
We use Mathlib's `integrable_prod_iff'` on these sections before applying
`integral_integral_swap`.  This works also for signed integrable functions.
-/

noncomputable section

open MeasureTheory Set

namespace GNRS.Windows

/-- The window operator in (12) divides by the radius, so its total mass is two. -/
def average (g : ℝ → ℝ) (r t : ℝ) : ℝ :=
  (1 / r) * ∫ s in Icc (t - r) (t + r), g s

variable {g : ℝ → ℝ} {r : ℝ}

/-- Each source value contributes precisely on the window centered at its source. -/
private theorem centers (g : ℝ → ℝ) (r s : ℝ) :
    (fun t => (Icc (t - r) (t + r)).indicator g s) =
      (Icc (s - r) (s + r)).indicator (fun _ => g s) := by
  funext t
  simp only [indicator, mem_Icc, sub_le_iff_le_add, and_comm]

/-- Integrating over centers therefore multiplies each value by the diameter. -/
private theorem integral_centers (hr : 0 < r) (g : ℝ → ℝ) (s : ℝ) :
    (∫ t, (Icc (t - r) (t + r)).indicator g s) = 2 * r * g s := by
  rw [centers, integral_indicator_const _ measurableSet_Icc,
    Real.volume_real_Icc_of_le (sub_le_self s hr.le |>.trans (le_add_of_nonneg_right hr.le)),
    smul_eq_mul]
  ring

/-- The integrand on the strip `|s - t| ≤ r` is absolutely integrable.
Its sections at fixed `s` are bounded and supported on compact intervals,
and their norm integrals are exactly `2 * r * ‖g s‖`. -/
private theorem strip_integrable (hg : Integrable g) (hr : 0 < r) :
    Integrable (Function.uncurry fun t => (Icc (t - r) (t + r)).indicator g)
      (volume.prod volume) := by
  have hstrip : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Icc (p.1 - r) (p.1 + r)} :=
    (measurableSet_le (measurable_fst.sub measurable_const) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.add measurable_const))
  refine (integrable_prod_iff' ?_).2 ⟨?_, ?_⟩
  · exact hg.aestronglyMeasurable.comp_snd.indicator hstrip
  · refine Filter.Eventually.of_forall fun s => ?_
    simp only [Function.uncurry]
    rw [centers, integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const isCompact_Icc.measure_ne_top
  · simp_rw [Function.uncurry, norm_indicator_eq_indicator_norm, integral_centers hr]
    exact hg.norm.const_mul (2 * r)

/-- For every positive radius the window operator preserves integrability. -/
theorem average_integrable (hg : Integrable g) (hr : 0 < r) :
    Integrable (average g r) := by
  unfold average
  simp_rw [← integral_indicator measurableSet_Icc]
  exact (strip_integrable hg hr).integral_prod_left.const_mul (1 / r)

/-- A nonnegative source gives a nonnegative value at every center. -/
theorem average_nonneg (hg : ∀ s, 0 ≤ g s) (hr : 0 < r) (t : ℝ) :
    0 ≤ average g r t :=
  mul_nonneg (div_nonneg zero_le_one hr.le) (integral_nonneg hg)

/-- Fubini's theorem counts each source value with multiplicity `2 * r`,
leaving a factor of two after normalization by `r`. -/
theorem integral_average (hg : Integrable g) (hr : 0 < r) :
    (∫ t, average g r t) = 2 * ∫ s, g s := by
  unfold average
  simp_rw [← integral_indicator measurableSet_Icc]
  rw [integral_const_mul, integral_integral_swap (strip_integrable hg hr)]
  simp_rw [integral_centers hr]
  rw [integral_const_mul, ← mul_assoc, mul_left_comm (1 / r) 2 r, one_div,
    inv_mul_cancel₀ hr.ne', mul_one]

#print axioms average_integrable
#print axioms average_nonneg
#print axioms integral_average

end GNRS.Windows
