import Proofs.Combinatorics.GNRSTrace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Signed cost on a parametrized edge

For an oriented edge in §6 of `Research/GNRSChangingLengths.md`, the
height increment per unit of original length is constant. The signed
cost per unit length is then a constant `c`. We integrate both parts of
that cost against the same length parameter and split at arbitrary
times, including the ends of the edge.
-/

noncomputable section

namespace GNRS.Trace

open MeasureTheory

variable {X : Type*} [MetricSpace X]

/-- Integrating a continuous test along a contraction gives a linear
functional because every pullback is integrable on each finite interval. -/
private def arcIntegral (P : ℝ → X) (hP : LipschitzWith 1 P) (s t : ℝ) :
    C(X, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ x in s..t, f (P x)
  map_add' f g := intervalIntegral.integral_add
    ((f.continuous.comp hP.continuous).intervalIntegrable s t)
    ((g.continuous.comp hP.continuous).intervalIntegrable s t)
  map_smul' r f := intervalIntegral.integral_smul r (fun x => f (P x))

/-- Summary on the parameter interval from `s` to `t`. The two
nonnegative densities record the two signs separately. A forward
traversal requires `s ≤ t`, imposed in the validity estimates below. -/
def arc (P : ℝ → X) (hP : LipschitzWith 1 P) (c s t : ℝ) : Data X where
  src := P s
  dst := P t
  len := t - s
  ds := arcIntegral P hP s t
  plus := max c 0 • arcIntegral P hP s t
  minus := max (-c) 0 • arcIntegral P hP s t

/-- The original length parameter is used even when the cost is signed. -/
theorem arc_ds (P : ℝ → X) (hP : LipschitzWith 1 P) (c s t : ℝ) (f : C(X, ℝ)) :
    (arc P hP c s t).ds f = ∫ x in s..t, f (P x) := rfl

/-- Subtracting the two parts recovers the prescribed signed density. -/
theorem arc_cost (P : ℝ → X) (hP : LipschitzWith 1 P) (c s t : ℝ) (f : C(X, ℝ)) :
    (arc P hP c s t).cost f = c * ∫ x in s..t, f (P x) := by
  change max c 0 * (∫ x in s..t, f (P x)) - max (-c) 0 * (∫ x in s..t, f (P x)) = _
  rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]

/-- Adjacent intervals give the same summary as the uncut interval.
Linearity then propagates the integral identity to both signs. -/
theorem arc_join (P : ℝ → X) (hP : LipschitzWith 1 P) (c s u t : ℝ) :
    (arc P hP c s u).join (arc P hP c u t) = arc P hP c s t := by
  have hadd : arcIntegral P hP s u + arcIntegral P hP u t = arcIntegral P hP s t := by
    apply LinearMap.ext
    intro f
    exact intervalIntegral.integral_add_adjacent_intervals
      ((f.continuous.comp hP.continuous).intervalIntegrable s u)
      ((f.continuous.comp hP.continuous).intervalIntegrable u t)
  have hlen : u - s + (t - u) = t - s := by ring
  simp only [arc, Data.join, hlen, ← smul_add, hadd]

/-- The endpoint height change fixes the total signed cost. For weighted
tests, contraction confines the entire arc to the initial ball. -/
theorem arc_bounds (P : ℝ → X) (hP : LipschitzWith 1 P) (c s t : ℝ) (hst : s ≤ t)
    (hlo : -(1 / 1000) ≤ c) (hhi : c ≤ 3) (H : X → ℝ)
    (heq : H (P t) - H (P s) = (1 - c) * (t - s)) :
    Bounds H (arc P hP c s t) := by
  have hball (x : ℝ) (hx : x ∈ Set.Icc s t) : dist (P s) (P x) ≤ t - s := by
    refine (hP.dist_le_mul s x).trans ?_
    rw [NNReal.coe_one, one_mul, dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
    exact sub_le_sub_right hx.2 s
  have hmono (f g : C(X, ℝ)) (hfg : ∀ y, dist (P s) y ≤ t - s → f y ≤ g y) :
      (arc P hP c s t).ds f ≤ (arc P hP c s t).ds g :=
    intervalIntegral.integral_mono_on hst
      ((f.continuous.comp hP.continuous).intervalIntegrable s t)
      ((g.continuous.comp hP.continuous).intervalIntegrable s t)
      (fun x hx => hfg (P x) (hball x hx))
  -- First compare tests at fixed density, then increase that density.
  -- Only the larger test needs to be nonnegative for the second step.
  have hpart (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (f g : C(X, ℝ))
      (hfg : ∀ y, dist (P s) y ≤ t - s → f y ≤ g y ∧ 0 ≤ g y) :
      a * (arc P hP c s t).ds f ≤ b * (arc P hP c s t).ds g := by
    have hg : 0 ≤ (arc P hP c s t).ds g := by
      rw [arc_ds]
      exact intervalIntegral.integral_nonneg hst fun x hx => (hfg (P x) (hball x hx)).2
    exact (mul_le_mul_of_nonneg_left (hmono f g fun y hy => (hfg y hy).1) ha).trans
      (mul_le_mul_of_nonneg_right hab hg)
  refine ⟨hball t ⟨hst, le_rfl⟩, ?_, ?_, hmono, ?_, ?_⟩
  · rw [arc_ds]
    simp [arc]
  · rw [arc_cost]
    simp [arc, heq]
    ring
  · exact hpart (max c 0) 3 (le_max_right _ _) (max_le hhi (by norm_num))
  · exact hpart (max (-c) 0) (1 / 1000) (le_max_right _ _)
      (max_le (neg_le.mp hlo) (by norm_num))

/-- Rebase the initial time to zero. Admissibility of every subinterval
supplies the left and right remainders, even at a degenerate split. -/
theorem arc_runs (P : ℝ → X) (hP : LipschitzWith 1 P) (c s t : ℝ) (hst : s ≤ t)
    {E : Data X → Prop}
    (h : ∀ x y, s ≤ x → x ≤ y → y ≤ t → E (arc P hP c x y)) :
    ∃ Q, Runs E (arc P hP c s t) Q := by
  have hv (x y : ℝ) (hx : s ≤ x) (hxy : x ≤ y) (hy : y ≤ t) :
      Valid E (arc P hP c x y) := .step (h x y hx hxy hy)
  refine ⟨fun r => P (r + s), sub_nonneg.mpr hst, ?_, ?_,
    (hP.continuous.comp (continuous_id.add continuous_const)).continuousOn, ?_, ?_, ?_⟩
  · rw [zero_add]
    rfl
  · change P (t - s + s) = P t
    rw [sub_add_cancel]
  · intro x y hx hxy hy
    have hxs : s ≤ x + s := le_add_of_nonneg_left hx
    have hxys : x + s ≤ y + s := add_le_add_left hxy s
    have hys : y + s ≤ t := le_sub_iff_add_le.mp hy
    refine ⟨arc P hP c (x + s) (y + s), hv _ _ hxs hxys hys, ?_, ?_, rfl, rfl⟩
    · refine ⟨arc P hP c s (x + s), arc P hP c (y + s) t,
        hv _ _ le_rfl hxs (hxys.trans hys), hv _ _ (hxs.trans hxys) hys le_rfl, rfl, rfl, ?_⟩
      rw [arc_join, arc_join]
    · exact add_sub_add_right_eq_sub y x s
  · intro f
    -- Lebesgue measure ignores the left endpoint. Translation of the
    -- resulting interval integral recovers the original time interval.
    change (∫ x in s..t, f (P x)) = ∫ r in Set.Icc 0 (t - s), f (P (r + s))
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (sub_nonneg.mpr hst),
      intervalIntegral.integral_comp_add_right (fun x => f (P x)) s, zero_add, sub_add_cancel]
  · intro x hx hx'
    have hxs : s ≤ x + s := le_add_of_nonneg_left hx
    have hxt : x + s ≤ t := le_sub_iff_add_le.mp hx'
    exact ⟨arc P hP c s (x + s), arc P hP c (x + s) t,
      hv _ _ le_rfl hxs hxt, hv _ _ hxs hxt le_rfl, rfl, rfl, add_sub_cancel_right x s,
      (arc_join P hP c s (x + s) t).symm⟩

#print axioms arc_ds
#print axioms arc_cost
#print axioms arc_join
#print axioms arc_bounds
#print axioms arc_runs

end GNRS.Trace
