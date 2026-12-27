import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr

/-!
# Dyadic affine approximation along one walk

This is the real-variable estimate (9) in §5 of `Research/GNRSChangingLengths.md`.
The input is a contraction on the line, constant on each of the two rays
outside `[0,L]`.  The constants on the two rays need not agree.  A walk is
allowed to repeat points, since only its arclength parameter occurs here.

The argument uses the chord of each centered window.  If its normalized
uniform error and slope are `e` and `m`, give the window energy
`3 e² + 12 m²`.  On bisecting a window the mean energy of its two
children exceeds the parent energy by at least `e²`.  After integration
over the center, translation invariance identifies the mean over the two
children with the integral at half the radius.  The estimate then telescopes,
without choosing grids or differentiating the contraction.

Mathlib supplies continuity of the maximum on a fixed compact set
(`IsCompact.continuous_sSup`), upper semicontinuity of the infimum
(`upperSemicontinuous_ciInf`), translation invariance for integrals, and
Tonelli's theorem for series (`MeasureTheory.lintegral_tsum`).
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace GNRS.AffineEnergy

/-- A contraction of the arclength interval, already extended by endpoint
values.  This includes the degenerate interval `L = 0`. -/
structure OnWalk (F : ℝ → ℝ) (L : ℝ) : Prop where
  length_nonneg : 0 ≤ L
  contraction : LipschitzWith 1 F
  left : ∀ t ≤ 0, F t = F 0
  right : ∀ t ≥ L, F t = F L

/-- Signed normalized error at offset `v` from the center `t`.
The affine comparison has value `p.1` at the center and slope `p.2`. -/
def residual (F : ℝ → ℝ) (s t : ℝ) (p : ℝ × ℝ) (v : ℝ) : ℝ :=
  (F (t + v) - (p.1 + p.2 * v)) / s

/-- Uniform normalized error of a particular affine comparison at radius `s`. -/
def uniformError (F : ℝ → ℝ) (s t : ℝ) (p : ℝ × ℝ) : ℝ :=
  sSup ((fun v => |residual F s t p v|) '' Icc (-s) s)

/-- The quantity `E_F(t,s)` in (9).  Centered coefficients parametrize
all affine functions, including the constants. -/
def affineError (F : ℝ → ℝ) (s t : ℝ) : ℝ :=
  ⨅ p, uniformError F s t p

/-- The chord's value at the center and its slope, computed from the two ends. -/
def chord (F : ℝ → ℝ) (s t : ℝ) : ℝ × ℝ :=
  ((F (t - s) + F (t + s)) / 2, (F (t + s) - F (t - s)) / (2 * s))

/-- An explicit affine comparison, used to prove the stronger bound for chords. -/
def chordError (F : ℝ → ℝ) (s t : ℝ) : ℝ :=
  uniformError F s t (chord F s t)

/-- Energy at an individual window.  The relative coefficients absorb
the change of slope in both children. -/
def energy (F : ℝ → ℝ) (s t : ℝ) : ℝ :=
  3 * chordError F s t ^ 2 + 12 * (chord F s t).2 ^ 2

variable {F : ℝ → ℝ} {L s t v : ℝ}

section Uniform

/-- Every offset in the window contributes to the uniform error. -/
theorem abs_residual_le (hF : Continuous F) (p : ℝ × ℝ) (hv : v ∈ Icc (-s) s) :
    |residual F s t p v| ≤ uniformError F s t p := by
  refine le_csSup (isCompact_Icc.bddAbove_image ?_) (mem_image_of_mem _ hv)
  exact (show Continuous (fun w => |residual F s t p w|) by
    unfold residual
    fun_prop).continuousOn

/-- A uniform pointwise bound passes to the supremum. -/
theorem uniformError_le (hs : 0 < s) {p : ℝ × ℝ} {c : ℝ}
    (h : ∀ v ∈ Icc (-s) s, |residual F s t p v| ≤ c) :
    uniformError F s t p ≤ c := by
  have hne : (Icc (-s) s).Nonempty := ⟨0, neg_nonpos.mpr hs.le, hs.le⟩
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨v, hv, rfl⟩
  exact h v hv

theorem uniformError_nonneg (F : ℝ → ℝ) (s t : ℝ) (p : ℝ × ℝ) :
    0 ≤ uniformError F s t p := by
  apply Real.sSup_nonneg
  rintro _ ⟨v, _, rfl⟩
  exact abs_nonneg _

/-- Compactness controls variation of the maximum as the window moves,
even if the affine coefficients vary continuously with its center. -/
theorem continuous_uniformError (hF : Continuous F) (s : ℝ) {p : ℝ → ℝ × ℝ}
    (hp : Continuous p) : Continuous fun t => uniformError F s t (p t) := by
  refine isCompact_Icc.continuous_sSup
    (f := fun t v => |residual F s t (p t) v|) ?_
  change Continuous (fun z : ℝ × ℝ => |residual F s z.1 (p z.1) z.2|)
  unfold residual
  fun_prop

theorem continuous_chord (hF : Continuous F) (s : ℝ) : Continuous (chord F s) := by
  unfold chord
  fun_prop

theorem continuous_chordError (hF : Continuous F) (s : ℝ) :
    Continuous (chordError F s) :=
  continuous_uniformError hF s (continuous_chord hF s)

theorem continuous_energy (hF : Continuous F) (s : ℝ) : Continuous (energy F s) := by
  have hc := continuous_chord hF s
  have he := continuous_chordError hF s
  unfold energy
  fun_prop

theorem chordError_nonneg (F : ℝ → ℝ) (s t : ℝ) : 0 ≤ chordError F s t :=
  uniformError_nonneg F s t _

theorem affineError_nonneg (F : ℝ → ℝ) (s t : ℝ) : 0 ≤ affineError F s t :=
  Real.iInf_nonneg (uniformError_nonneg F s t)

private theorem uniformError_bddBelow (F : ℝ → ℝ) (s t : ℝ) :
    BddBelow (range (uniformError F s t)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact uniformError_nonneg F s t p

/-- The chord is one member of the full family of affine comparisons. -/
theorem affineError_le_chordError (F : ℝ → ℝ) (s t : ℝ) :
    affineError F s t ≤ chordError F s t :=
  ciInf_le (uniformError_bddBelow F s t) _

/-- Taking the infimum over an uncountable family of affine functions is
legitimate here because each comparison has continuous error. -/
theorem measurable_affineError (hF : Continuous F) (s : ℝ) :
    Measurable (affineError F s) := by
  refine UpperSemicontinuous.measurable
    (upperSemicontinuous_ciInf (f := fun p t => uniformError F s t p)
      (uniformError_bddBelow F s) fun p => ?_)
  exact (continuous_uniformError hF s (p := fun _ => p) continuous_const).upperSemicontinuous

end Uniform


section Bisection

/-- The signed discrepancy of the chord at the midpoint, divided by the
radius.  Its square measures the change in squared slope under bisection. -/
def midpointError (F : ℝ → ℝ) (s t : ℝ) : ℝ :=
  (F t - (chord F s t).1) / s

/-- On either half, the chord of the half differs from the parent chord
by an affine function.  Its endpoint values are zero and the midpoint error.
Here `z` is the interpolation weight of the midpoint. -/
private theorem compare_half {x y z d e : ℝ} (hy : |y| ≤ e)
    (hz : z ∈ Icc (0 : ℝ) 1) (hx : x = y / 2 + z * d) :
    |x| ≤ e / 2 + |d| := by
  rw [hx]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right hy (by norm_num)
  · rw [abs_mul, abs_of_nonneg hz.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hz.2

/-- Recenter and rescale the residual on each half, then take the maximum.
The factor `1/2` on the child errors is the ratio of the radii. -/
theorem chordError_split (hF : Continuous F) (hs : 0 < s) (t : ℝ) :
    chordError F s t ≤
      max (chordError F (s / 2) (t - s / 2)) (chordError F (s / 2) (t + s / 2)) / 2 +
        |midpointError F s t| := by
  apply uniformError_le hs
  intro v hv
  rcases le_total v 0 with h | h
  · -- The left child has center t − s/2 and offset v + s/2.
    have hw : v + s / 2 ∈ Icc (-(s / 2)) (s / 2) := ⟨by linarith [hv.1], by linarith⟩
    refine compare_half (z := (s + v) / s)
      ((abs_residual_le hF (t := t - s / 2) (chord F (s / 2) (t - s / 2)) hw).trans
        (le_max_left _ _)) ?_ ?_
    · exact ⟨div_nonneg (by linarith [hv.1]) hs.le, (div_le_one hs).mpr (by linarith)⟩
    · simp only [residual, midpointError, chord, show t - s / 2 + (v + s / 2) = t + v by ring,
        show t - s / 2 - s / 2 = t - s by ring, sub_add_cancel]
      field_simp
      ring
  · -- The right child has center t + s/2 and offset v − s/2.
    have hw : v - s / 2 ∈ Icc (-(s / 2)) (s / 2) := ⟨by linarith, by linarith [hv.2]⟩
    refine compare_half (z := (s - v) / s)
      ((abs_residual_le hF (t := t + s / 2) (chord F (s / 2) (t + s / 2)) hw).trans
        (le_max_right _ _)) ?_ ?_
    · exact ⟨div_nonneg (by linarith [hv.2]) hs.le, (div_le_one hs).mpr (by linarith)⟩
    · simp only [residual, midpointError, chord, show t + s / 2 + (v - s / 2) = t + v by ring,
        show t + s / 2 + s / 2 = t + s by ring, add_sub_cancel_right]
      field_simp
      ring

/-- The child slopes are the parent slope plus and minus the same signed
midpoint error.  Squaring and averaging cancels the cross terms. -/
theorem slope_identity (F : ℝ → ℝ) (hs : 0 < s) (t : ℝ) :
    (chord F s t).2 ^ 2 + midpointError F s t ^ 2 =
      ((chord F (s / 2) (t - s / 2)).2 ^ 2 + (chord F (s / 2) (t + s / 2)).2 ^ 2) / 2 := by
  simp only [midpointError, chord, show t - s / 2 - s / 2 = t - s by ring,
    show t + s / 2 + s / 2 = t + s by ring, add_sub_cancel_right, sub_add_cancel]
  field_simp
  ring

/-- A weighted square inequality.  Before replacing the squared maximum by
the sum of squares, the slack is `(max x y - 4 |d|)² / 2`. -/
private theorem square_split {e x y d : ℝ} (he : 0 ≤ e)
    (h : e ≤ max x y / 2 + |d|) :
    4 * e ^ 2 ≤ 3 / 2 * (x ^ 2 + y ^ 2) + 12 * d ^ 2 := by
  have hmax : max x y ^ 2 ≤ x ^ 2 + y ^ 2 := by
    rcases le_total x y with hxy | hxy
    · rw [max_eq_right hxy]
      exact le_add_of_nonneg_left (sq_nonneg x)
    · rw [max_eq_left hxy]
      exact le_add_of_nonneg_right (sq_nonneg y)
  have he2 := (sq_le_sq₀ he (he.trans h)).mpr h
  nlinarith only [he2, hmax, sq_abs d, sq_nonneg (max x y - 4 * |d|)]

/-- The key local inequality.  The extra square on the left is the cost
of the parent window.  No differentiability or Lipschitz bound is used here. -/
theorem energy_split (hF : Continuous F) (hs : 0 < s) (t : ℝ) :
    chordError F s t ^ 2 + energy F s t ≤
      (energy F (s / 2) (t - s / 2) + energy F (s / 2) (t + s / 2)) / 2 := by
  have he := square_split (chordError_nonneg F s t) (chordError_split hF hs t)
  unfold energy
  linarith only [he, slope_identity F hs t]

end Bisection

section EnergyBound

/-- Distances along the walk dominate signed increments in both directions. -/
private theorem increment_le (h : OnWalk F L) {x y : ℝ} (hxy : x ≤ y) :
    |F y - F x| ≤ y - x := by
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul, abs_of_nonneg (sub_nonneg.mpr hxy)]
    using h.contraction.dist_le_mul y x

/-- A steep chord forces a small uniform error.  For positive slope use the
left endpoint for the upper bound on the residual and the right endpoint
for the lower bound.  For negative slope reverse the two endpoints. -/
theorem chordError_le (h : OnWalk F L) (hs : 0 < s) (t : ℝ) :
    chordError F s t ≤ 2 * (1 - |(chord F s t).2|) := by
  let m := (chord F s t).2
  have hm : m * (2 * s) = F (t + s) - F (t - s) :=
    div_mul_cancel₀ _ (by positivity)
  have hm' : |m| ≤ 1 := by
    rw [← mul_le_mul_iff_left₀ (show 0 < 2 * s by positivity), one_mul,
      ← abs_of_pos (show 0 < 2 * s by positivity), ← abs_mul, hm]
    have hbound := increment_le h (show t - s ≤ t + s by linarith)
    rw [abs_of_pos (by positivity : 0 < 2 * s)]
    linarith
  apply uniformError_le hs
  intro v hv
  have hleft := abs_le.mp (increment_le h (show t - s ≤ t + v by linarith [hv.1]))
  have hright := abs_le.mp (increment_le h (show t + v ≤ t + s by linarith [hv.2]))
  change |(F (t + v) - ((F (t - s) + F (t + s)) / 2 + m * v)) / s| ≤ 2 * (1 - |m|)
  rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
  have h₁ := mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr hv.2)
  have h₂ := mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr hv.1)
  rcases le_total 0 m with hm₀ | hm₀
  · rw [abs_of_nonneg hm₀] at h₁ h₂ ⊢
    exact abs_le.mpr ⟨by linarith only [hright.2, hm, h₂], by linarith only [hleft.2, hm, h₁]⟩
  · rw [abs_of_nonpos hm₀] at h₁ h₂ ⊢
    exact abs_le.mpr ⟨by linarith only [hleft.1, hm, h₁], by linarith only [hright.1, hm, h₂]⟩

theorem energy_nonneg (F : ℝ → ℝ) (s t : ℝ) : 0 ≤ energy F s t := by
  unfold energy
  positivity

/-- The normalized energy is at most twelve, including on straight
segments with slope one, where the bound is attained. -/
theorem energy_le (h : OnWalk F L) (hs : 0 < s) (t : ℝ) : energy F s t ≤ 12 := by
  have he := chordError_nonneg F s t
  have hb := chordError_le h hs t
  have hsq := (sq_le_sq₀ he (he.trans hb)).mpr hb
  have hm : 0 ≤ 1 - |(chord F s t).2| := by linarith
  unfold energy
  nlinarith only [hsq, sq_abs (chord F s t).2, mul_nonneg (abs_nonneg (chord F s t).2) hm]

/-- A window wholly contained in either constant ray has no energy. -/
theorem energy_eq_zero (h : OnWalk F L) (hs : 0 < s) (ht : t ∉ Icc (-s) (L + s)) :
    energy F s t = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, ∀ v ∈ Icc (-s) s, F (t + v) = a := by
    rcases not_and_or.mp ht with hleft | hright
    · exact ⟨F 0, fun v hv => h.left _ (by linarith [hv.2])⟩
    · exact ⟨F L, fun v hv => h.right _ (by linarith [hv.1])⟩
  have hc : chord F s t = (a, 0) := by
    have hss : -s ≤ s := by linarith
    unfold chord
    rw [sub_eq_add_neg, ha _ (left_mem_Icc.mpr hss), ha _ (right_mem_Icc.mpr hss)]
    congr 1 <;> ring
  have he : chordError F s t = 0 := by
    refine le_antisymm (uniformError_le hs ?_) (chordError_nonneg F s t)
    intro v hv
    simp [residual, hc, ha v hv]
  simp [energy, he, hc]

/-- An integrable majorant that remembers the extra interval of length
`s` at each end.  These two terms disappear when the radius tends to zero. -/
private theorem energy_majorant (h : OnWalk F L) (hs : 0 < s) (t : ℝ) :
    energy F s t ≤ (Icc (-s) (L + s)).indicator (fun _ => (12 : ℝ)) t := by
  by_cases ht : t ∈ Icc (-s) (L + s)
  · rw [indicator_of_mem ht]
    exact energy_le h hs t
  · rw [indicator_of_notMem ht, energy_eq_zero h hs ht]

private theorem integrable_majorant (s L : ℝ) :
    Integrable ((Icc (-s) (L + s)).indicator (fun _ => (12 : ℝ))) := by
  rw [integrable_indicator_iff measurableSet_Icc]
  exact integrable_const _

theorem integrable_energy (h : OnWalk F L) (hs : 0 < s) : Integrable (energy F s) := by
  refine (integrable_majorant s L).mono'
    (continuous_energy h.contraction.continuous s).aestronglyMeasurable (ae_of_all _ ?_)
  intro t
  rw [Real.norm_of_nonneg (energy_nonneg F s t)]
  exact energy_majorant h hs t

theorem integral_energy_le (h : OnWalk F L) (hs : 0 < s) :
    (∫ t, energy F s t) ≤ 12 * (L + 2 * s) := by
  refine (integral_mono (integrable_energy h hs) (integrable_majorant s L)
    (energy_majorant h hs)).trans ?_
  rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le
    (show -s ≤ L + s by linarith [h.length_nonneg]), smul_eq_mul]
  exact le_of_eq (by ring)

end EnergyBound

section Telescoping

theorem integrable_chordError_sq (h : OnWalk F L) (hs : 0 < s) :
    Integrable fun t => chordError F s t ^ 2 := by
  refine (integrable_energy h hs).mono'
    ((continuous_chordError h.contraction.continuous s).pow 2).aestronglyMeasurable
    (ae_of_all _ ?_)
  intro t
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  unfold energy
  linarith only [sq_nonneg (chordError F s t), sq_nonneg (chord F s t).2]

/-- The two centers of the child windows translate by opposite amounts.
Lebesgue measure is translation invariant, so each child contributes
exactly the full integral at radius `s / 2` before the averaging. -/
theorem integral_energy_split (h : OnWalk F L) (hs : 0 < s) :
    (∫ t, chordError F s t ^ 2) + (∫ t, energy F s t) ≤ ∫ t, energy F (s / 2) t := by
  have hi := integrable_energy h hs
  have he := integrable_chordError_sq h hs
  have hj := integrable_energy h (half_pos hs)
  have hl := hj.comp_sub_right (s / 2)
  have hr := hj.comp_add_right (s / 2)
  rw [← integral_add he hi]
  refine (integral_mono (he.add hi) ((hl.add hr).div_const 2)
    (energy_split h.contraction.continuous hs)).trans ?_
  rw [integral_div, integral_add' hl hr, integral_sub_right_eq_self, integral_add_right_eq_self]
  exact le_of_eq (by ring)

/-- Energy integrated at radius `2 ^ j`. Integer exponents cover all
positive dyadic radii, above and below unit scale. -/
def dyadicEnergy (F : ℝ → ℝ) (j : ℤ) : ℝ :=
  ∫ t, energy F (2 ^ j) t

theorem dyadic_split (h : OnWalk F L) (j : ℤ) :
    (∫ t, chordError F (2 ^ j) t ^ 2) + dyadicEnergy F j ≤ dyadicEnergy F (j - 1) := by
  unfold dyadicEnergy
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  exact integral_energy_split h (by positivity)

/-- Intervening exponents can safely be skipped since each step costs
a nonnegative integral. -/
theorem antitone_dyadicEnergy (h : OnWalk F L) : Antitone (dyadicEnergy F) := by
  refine antitone_int_of_succ_le fun j => ?_
  have hj := dyadic_split h (j + 1)
  rw [add_sub_cancel_right] at hj
  exact (le_add_of_nonneg_left (integral_nonneg fun t => sq_nonneg _)).trans hj

/-- For any lower exponent `k` the integral at that finer scale pays for
all windows in `J`, with no requirement that its exponents be consecutive. -/
theorem finite_chordError_sq_le_energy (h : OnWalk F L) (J : Finset ℤ)
    (k : ℤ) (hk : ∀ j ∈ J, k < j) :
    (∑ j ∈ J, ∫ t, chordError F (2 ^ j) t ^ 2) ≤ dyadicEnergy F k := by
  induction J using Finset.induction_on_min generalizing k with
  | empty =>
    rw [Finset.sum_empty]
    exact integral_nonneg (energy_nonneg F _)
  | insert i J hi ih =>
    have hki := hk i (Finset.mem_insert_self _ _)
    have hni : i ∉ J := fun hmem => (hi i hmem).false
    rw [Finset.sum_insert hni]
    exact (add_le_add le_rfl (ih i hi)).trans
      ((dyadic_split h i).trans (antitone_dyadicEnergy h (show k ≤ i - 1 by omega)))

/-- Making the lower exponent arbitrarily negative eliminates the two
endpoint contributions, even for the degenerate walk of length zero. -/
theorem finite_chordError_sq (h : OnWalk F L) (J : Finset ℤ) :
    (∑ j ∈ J, ∫ t, chordError F (2 ^ j) t ^ 2) ≤ 12 * L := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨m, hm, _⟩ := exists_mem_Ico_zpow (show 0 < ε / 24 by positivity)
    (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨b, hb⟩ := J.finite_toSet.bddBelow
  let k := min (b - 1) m
  have hk : ∀ j ∈ J, k < j := by
    intro j hj
    have hbj : b ≤ j := hb hj
    exact lt_of_le_of_lt (min_le_left _ _) (by omega)
  have hsmall : (2 : ℝ) ^ k ≤ ε / 24 :=
    (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (min_le_right _ _)).trans hm
  refine (finite_chordError_sq_le_energy h J k hk).trans ?_
  unfold dyadicEnergy
  exact (integral_energy_le h (by positivity)).trans (by linarith)

end Telescoping

section AllScales

/-- Tonelli passes from arbitrary finite sets of exponents to the full
two-sided dyadic series.  Use extended nonnegative reals here, so a
divergent sum is charged infinity at its center. -/
theorem lintegral_chordError_sq (h : OnWalk F L) :
    (∫⁻ t, ∑' j : ℤ, ENNReal.ofReal (chordError F (2 ^ j) t ^ 2)) ≤
      ENNReal.ofReal (12 * L) := by
  have hmeas (j : ℤ) : AEMeasurable
      (fun t => ENNReal.ofReal (chordError F (2 ^ j) t ^ 2)) volume :=
    ((continuous_chordError h.contraction.continuous _).pow 2).measurable.ennreal_ofReal.aemeasurable
  rw [lintegral_tsum hmeas]
  have heq (j : ℤ) :
      (∫⁻ t, ENNReal.ofReal (chordError F (2 ^ j) t ^ 2)) =
        ENNReal.ofReal (∫ t, chordError F (2 ^ j) t ^ 2) :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_chordError_sq h (by positivity))
      (ae_of_all _ fun _ => sq_nonneg _)).symm
  simp_rw [heq]
  refine CompleteLattice.summable.tsum_le_of_sum_le fun J => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => integral_nonneg fun t => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (finite_chordError_sq h J)

/-- Estimate (9) in nonnegative extended reals.  Minimization over every
affine function can only improve on the explicit chord. -/
theorem lintegral_affineError_sq (h : OnWalk F L) :
    (∫⁻ t, ∑' j : ℤ, ENNReal.ofReal (affineError F (2 ^ j) t ^ 2)) ≤
      ENNReal.ofReal (12 * L) := by
  refine le_trans (lintegral_mono fun t => ?_) (lintegral_chordError_sq h)
  refine tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal ?_
  exact (sq_le_sq₀ (affineError_nonneg F _ t) (chordError_nonneg F _ t)).mpr
    (affineError_le_chordError F _ t)

private theorem measurable_series (h : OnWalk F L) :
    AEMeasurable (fun t => ∑' j : ℤ, ENNReal.ofReal (affineError F (2 ^ j) t ^ 2))
      volume := by
  apply AEMeasurable.tsum
  intro j
  exact ((measurable_affineError h.contraction.continuous _).pow_const 2).ennreal_ofReal.aemeasurable

/-- The dyadic square sum is finite for almost every center.  A
contraction may have a corner, so no pointwise assertion is required. -/
theorem ae_summable_affineError_sq (h : OnWalk F L) :
    ∀ᵐ t ∂volume, Summable fun j : ℤ => affineError F (2 ^ j) t ^ 2 := by
  have hfin := ae_lt_top' (measurable_series h)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_affineError_sq h))
  filter_upwards [hfin] with t ht
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal ht.ne

/-- Conversion of the nonnegative series to real values.  At a center
where the series diverges both real-valued expressions default to zero.
The previous theorem shows that such centers form a null set. -/
private theorem toReal_series (F : ℝ → ℝ) (t : ℝ) :
    (∑' j : ℤ, ENNReal.ofReal (affineError F (2 ^ j) t ^ 2)).toReal =
      ∑' j : ℤ, affineError F (2 ^ j) t ^ 2 := by
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _)]

theorem integrable_affineError_sq_sum (h : OnWalk F L) :
    Integrable fun t => ∑' j : ℤ, affineError F (2 ^ j) t ^ 2 := by
  simp_rw [← toReal_series F]
  exact integrable_toReal_of_lintegral_ne_top (measurable_series h)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_affineError_sq h))

/-- Estimate (9) for the optimal affine errors, with an explicit constant
of twelve and every integer exponent included. -/
theorem integral_affineError_sq (h : OnWalk F L) :
    (∫ t, ∑' j : ℤ, affineError F (2 ^ j) t ^ 2) ≤ 12 * L := by
  have hbound := lintegral_affineError_sq h
  have hfin := ae_lt_top' (measurable_series h)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound)
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [← integral_toReal (measurable_series h) hfin,
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) h.length_nonneg)] at hr
  simpa only [toReal_series] using hr

end AllScales

#print axioms energy_split
#print axioms integral_energy_split
#print axioms finite_chordError_sq
#print axioms lintegral_chordError_sq
#print axioms lintegral_affineError_sq
#print axioms ae_summable_affineError_sq
#print axioms integrable_affineError_sq_sum
#print axioms integral_affineError_sq

end GNRS.AffineEnergy
