module

public import Proofs.Combinatorics.GNRSBadWindows

/-!
# A common slope on a good window

Estimate (10) of §5 in `Research/GNRSChangingLengths.md` for the chord
tests of `GNRS.Windows.Good`. The slope of the outer chord has absolute
value at most one. At every halving, the residuals of the larger chord at
the two ends of the smaller one control the slope change. The polygon
inequality `dist_le_range_sum_of_dist_le` adds these changes. For each
offset, `Nat.findGreatest` picks the last tested radius containing it,
including offsets smaller than the innermost radius.
-/

@[expose] public section

noncomputable section

namespace GNRS.Windows

open AffineEnergy RecordBlocks Finset

variable {F : ℝ → ℝ} {L γ t s v δ : ℝ} {K j n : ℕ}

/-- Subtracting the residual at the center removes the intercept at a
cost of at most twice the uniform error times the radius. -/
private lemma centered_estimate (hF : Continuous F) (hs : 0 < s) {p : ℝ × ℝ}
    (he : uniformError F s t p ≤ δ) (hv : |v| ≤ s) :
    |F (t + v) - F t - p.2 * v| ≤ 2 * δ * s := by
  have hv' := (abs_residual_le hF (t := t) p (abs_le.mp hv)).trans he
  have hz := (abs_residual_le hF (t := t) p
    (show 0 ∈ Set.Icc (-s) s from ⟨neg_nonpos.mpr hs.le, hs.le⟩)).trans he
  rw [← div_le_iff₀ hs, ← abs_of_pos hs, ← abs_div,
    show (F (t + v) - F t - p.2 * v) / s =
      residual F s t p v - residual F s t p 0 by
        simp only [AffineEnergy.residual, add_zero, mul_zero]
        ring, two_mul]
  exact (abs_sub _ _).trans (add_le_add hv' hz)

/-- The inner chord spans the full outer radius. Consequently its slope
minus the outer slope equals the difference of the normalized residuals. -/
private lemma slope_change (hF : Continuous F) (hs : 0 < s) {p : ℝ × ℝ}
    (he : uniformError F s t p ≤ δ) :
    dist p.2 (chord F (s / 2) t).2 ≤ 2 * δ := by
  have hl := (abs_residual_le hF (t := t) p
    (show -(s / 2) ∈ Set.Icc (-s) s from ⟨by linarith, by linarith⟩)).trans he
  have hr := (abs_residual_le hF (t := t) p
    (show s / 2 ∈ Set.Icc (-s) s from ⟨by linarith, by linarith⟩)).trans he
  rw [Real.dist_eq, show p.2 - (chord F (s / 2) t).2 =
      residual F s t p (-(s / 2)) - residual F s t p (s / 2) by
        simp only [chord, AffineEnergy.residual, sub_eq_add_neg]
        field_simp
        ring, two_mul]
  exact (abs_sub _ _).trans (add_le_add hl hr)

/-- Unless the finest scale is reached, the next halving excludes the
offset. This bounds the chosen radius without division by the offset. -/
private lemma fitting_radius (r : ℕ → ℝ) (half : ∀ i, r (i + 1) = r i / 2)
    (N : ℕ) (hv : |v| ≤ r 0) :
    ∃ k ≤ N, |v| ≤ r k ∧ r k ≤ 2 * max |v| (r N) := by
  let P (i : ℕ) := |v| ≤ r i
  let k := Nat.findGreatest P N
  have hk : k ≤ N := Nat.findGreatest_le N
  refine ⟨k, hk, Nat.findGreatest_spec (P := P) (Nat.zero_le N) hv, ?_⟩
  rcases hk.eq_or_lt with h | h
  · rw [h]
    linarith [le_max_left |v| (r N), le_max_right |v| (r N), abs_nonneg v]
  · have hnext : r (k + 1) < |v| := lt_of_not_ge
      (Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self k) h)
    rw [half] at hnext
    linarith [le_max_left |v| (r N)]

/-- The common slope of (10) is fixed before the choice of the offset.
The level `j` corresponds to radius `2^j`, and the tests start at `32 * 2^j`.
The last radius may lie below one, hence the integer exponent. -/
theorem Good.exists_slope (good : Good F K j n γ t) (h : OnWalk F L) (hγ : 0 < γ) :
    ∃ c : ℝ, |c| ≤ 1 ∧ ∀ v : ℝ, |v| ≤ 32 * scale j →
      |F (t + v) - F t - c * v| ≤
        20 * γ * max |v| ((2 : ℝ) ^ ((j : ℤ) + 5 - (K + n : ℕ))) := by
  -- Name the radii, slopes, and common tolerance of the tests.
  let r (i : ℕ) := (2 : ℝ) ^ ((j : ℤ) + 5 - i)
  let m (i : ℕ) := (chord F (r i) t).2
  let N := K + n
  let δ := γ / (↑(N + 1) : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  have hr (i : ℕ) : 0 < r i := by unfold r; positivity
  have half (i : ℕ) : r (i + 1) = r i / 2 := by
    unfold r
    rw [Nat.cast_add, Nat.cast_one, ← sub_sub, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0),
      zpow_one]
  have outer : r 0 = 32 * scale j := by
    unfold r scale
    rw [Nat.cast_zero, sub_zero, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    norm_num
    ring
  have test (i : ℕ) (hi : i ≤ N) : chordError F (r i) t ≤ δ :=
    good i (mem_range.mpr (Nat.lt_succ_of_le hi))
  -- A contraction has no chord steeper than one.
  refine ⟨m 0, ?_, ?_⟩
  · unfold m
    linarith only [chordError_nonneg F (r 0) t, chordError_le h (hr 0) t]
  intro v hv
  rw [← outer] at hv
  obtain ⟨k, hk, hvk, hrk⟩ := fitting_radius r half N hv
  -- Sum the slope changes down to the last window containing v.
  have hslope : |m k - m 0| ≤ (k : ℝ) * (2 * δ) := by
    have step {i : ℕ} (hi : i < k) : dist (m i) (m (i + 1)) ≤ 2 * δ := by
      unfold m
      rw [half]
      exact slope_change h.contraction.continuous (hr i) (test i (hi.le.trans hk))
    rw [abs_sub_comm]
    simpa only [Real.dist_eq, sum_const, card_range, nsmul_eq_mul] using
      dist_le_range_sum_of_dist_le (f := m) (d := fun _ => 2 * δ) k step
  -- Center at the chosen radius. Its error and the accumulated slope
  -- changes are both charged against the same tolerance budget.
  have hlocal : |F (t + v) - F t - m k * v| ≤ 2 * δ * r k :=
    centered_estimate h.contraction.continuous (hr k) (test k hk) hvk
  have htotal : ((k : ℝ) + 1) * δ ≤ γ := by
    have hk' : (k : ℝ) + 1 ≤ (↑(N + 1) : ℝ) := by exact_mod_cast Nat.succ_le_succ hk
    exact (mul_le_mul_of_nonneg_right hk' hδ.le).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  let D := max |v| (r N)
  have hD : 0 ≤ D := (abs_nonneg v).trans (le_max_left _ _)
  calc
    |F (t + v) - F t - m 0 * v|
        ≤ |F (t + v) - F t - m k * v| + |m k * v - m 0 * v| := abs_sub_le _ _ _
    _ ≤ 2 * δ * (2 * D) + (k : ℝ) * (2 * δ) * D := by
      rw [← sub_mul, abs_mul]
      exact add_le_add (hlocal.trans (mul_le_mul_of_nonneg_left hrk (by positivity)))
        (mul_le_mul hslope (le_max_left _ _) (abs_nonneg _) (by positivity))
    _ = (4 * δ + (k : ℝ) * (2 * δ)) * D := by ring
    _ ≤ 20 * γ * D := by
      apply mul_le_mul_of_nonneg_right _ hD
      have hkδ : 0 ≤ (k : ℝ) * δ := by positivity
      linarith only [htotal, hγ, hkδ]

end GNRS.Windows
