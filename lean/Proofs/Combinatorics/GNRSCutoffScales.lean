import Proofs.Combinatorics.GNRSSelectedCenters
import Proofs.Combinatorics.GNRSScaleInduction

/-!
# Dyadic cutoff profiles for the scale induction

The selected centers in §3 of `Research/GNRSChangingLengths.md` determine
the continuous profiles in §6. A real upper bound on the radii cuts out
a consecutive piece of the original list of levels, as required in §4.
This holds also for a sparse list and for a cutoff below its first entry.
-/

noncomputable section
namespace GNRS.Changing

open Finset Windows.SelectedCenters
open RecordBlocks (scale scale_pos Consecutive)

variable {X : Type*} [MetricSpace X]

private lemma scale_strictMono : StrictMono scale :=
  pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)

/-- Extend the continuous profiles by zero at all unlisted radii.
Continuity is required in the spatial variable only. -/
private def realProfile (levels : Finset ℕ) (centers : ℕ → Set X) (b : ℝ) :
    ℝ → C(X, ℝ) :=
  Function.extend scale (fun j => if j ∈ levels then
    ⟨cutoff centers b j, continuous_cutoff centers b j⟩ else 0) 0

private lemma realProfile_apply (levels : Finset ℕ) (centers : ℕ → Set X) (b : ℝ)
    (j : ℕ) (hj : j ∈ levels) (x : X) :
    realProfile levels centers b (scale j) x = cutoff centers b j x := by
  -- Injectivity recovers the original level, even across gaps.
  rw [realProfile, scale_strictMono.injective.extend_apply, ite_eq_left hj]
  rfl

/-- The shortening density uses width parameter `b`, loss tolerance `τ`
and rate `rate` bounded by `cap`. The external weight is one, so its
logarithm is zero. Empty sets of centers give zero profiles. -/
def cutoffScales (levels : Finset ℕ) (centers : ℕ → Set X) (b τ cap rate : ℝ)
    (hb : 0 < b) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1 / 1000) (hc : 768 * cap ≤ τ * b)
    (hr : 0 ≤ rate) (hr' : rate ≤ cap) : Scales X where
  radii := levels.image scale
  pos := by
    intro r hr
    obtain ⟨j, _, rfl⟩ := mem_image.mp hr
    exact scale_pos j
  gap := by
    intro r hr s hs hlt
    obtain ⟨i, _, rfl⟩ := mem_image.mp hr
    obtain ⟨j, _, rfl⟩ := mem_image.mp hs
    -- Distinct ordered levels differ by at least one doubling.
    have hij : i + 1 ≤ j := scale_strictMono.lt_iff_lt.mp hlt
    simpa only [scale, pow_succ'] using scale_strictMono.monotone hij
  b := b
  b_pos := hb
  ψ := realProfile levels centers b
  ψ_nonneg := by
    intro r hr x
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hr
    rw [realProfile_apply levels centers b j hj]
    exact (cutoff_bounds centers b j x).1
  ψ_lip := by
    intro r hr x y
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hr
    rw [realProfile_apply levels centers b j hj, realProfile_apply levels centers b j hj]
    exact cutoff_lip centers hb j x y
  τ := τ
  τ_nonneg := hτ
  τ_small := hτ'
  cap := cap
  cap_small := hc
  rate := rate
  rate_nonneg := hr
  rate_le := hr'
  g := 0
  g_lip := by
    intro r _ x y
    simp only [ContinuousMap.zero_apply, sub_self, abs_zero, zero_mul]
    exact mul_nonneg (mul_nonneg (by norm_num) (hr.trans hr')) dist_nonneg

/-- At every listed radius the spatial function is the original cutoff. -/
lemma cutoffScales_profile (levels : Finset ℕ) (centers : ℕ → Set X) (b τ cap rate : ℝ)
    (hb : 0 < b) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1 / 1000) (hc : 768 * cap ≤ τ * b)
    (hr : 0 ≤ rate) (hr' : rate ≤ cap) (j : ℕ) (hj : j ∈ levels) (x : X) :
    (cutoffScales levels centers b τ cap rate hb hτ hτ' hc hr hr').ψ (scale j) x =
      cutoff centers b j x :=
  realProfile_apply levels centers b j hj x

/-- The record count applies to the levels retained through any real
cutoff. In particular, `R` need not itself be a listed radius. -/
theorem Scales.prefix {S : Scales X} {levels : Finset ℕ} (h : S.radii = levels.image scale)
    (R : ℝ) : ∃ B, Consecutive levels B ∧ S.through R = B.image scale := by
  refine ⟨levels.filter (fun i => scale i ≤ R), ⟨filter_subset _ _, ?_⟩, ?_⟩
  · intro r i j _ hj hi _ hij
    exact mem_filter.mpr ⟨hi, (scale_strictMono.monotone hij).trans (mem_filter.mp hj).2⟩
  · rw [Scales.through, h, filter_image]

#print axioms cutoffScales
#print axioms cutoffScales_profile
#print axioms Scales.prefix

end GNRS.Changing
