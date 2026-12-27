import Proofs.Combinatorics.GNRSWidthGrid

/-!
# The finite marker indices at one cell

The display window has fixed width in grid units, independently of
the center height and scale. It contains an admissible marker near
each desired level at distance between `100 M R` and `200 M R` from
a true incident level. Its extra margins pay for the motion to the
center and rounding to the prescribed color.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Finset

/-- The unperturbed level with integer index `j`. -/
def height (k : ℕ) (a R : ℝ) (j : ℤ) : ℝ := unit k a * R * j

/-- Number of grid steps sufficient for the whole display window. -/
def span (k : ℕ) (a : ℝ) : ℕ := ⌈404 * coverBound k / unit k a⌉₊

/-- Total per-scale bound through a single anchor. -/
def perScale (k : ℕ) (a : ℝ) : ℕ := coverBound k * (span k a + 1)

/-- Include precisely the indices with the required color and offset
within the displayed window. The explicit integer interval makes the
result a finite set. -/
def indices (k : ℕ) (a R H : ℝ) (c : ℕ) : Finset ℤ :=
  let u := ⌈(H - 202 * coverBound k * R) / (unit k a * R)⌉
  (Icc u (u + span k a)).filter fun j =>
    Index k c j ∧ 98 * coverBound k * R ≤ |height k a R j - H| ∧
      |height k a R j - H| ≤ 202 * coverBound k * R

variable {k c : ℕ} {a R H h v : ℝ} {j : ℤ}

theorem indices_count (k c : ℕ) (a R H : ℝ) :
    (indices k a R H c).card ≤ span k a + 1 := by
  unfold indices
  apply le_trans (card_filter_le _ _)
  rw [Int.card_Icc]
  omega

theorem indices_spec (mem : j ∈ indices k a R H c) :
    Index k c j ∧ 98 * coverBound k * R ≤ |height k a R j - H| ∧
      |height k a R j - H| ≤ 202 * coverBound k * R := (mem_filter.mp mem).2

theorem indices_mem (ha : 0 < a) (hr : 0 < R) (index : Index k c j)
    (lo : 98 * coverBound k * R ≤ |height k a R j - H|)
    (hi : |height k a R j - H| ≤ 202 * coverBound k * R) : j ∈ indices k a R H c := by
  have hb := unit_pos k ha
  have pos := mul_pos hb hr
  let u := ⌈(H - 202 * coverBound k * R) / (unit k a * R)⌉
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨?_, ?_⟩, index, lo, hi⟩
  · apply Int.ceil_le.mpr
    apply (div_le_iff₀ pos).mpr
    unfold height at hi
    linarith only [(abs_le.mp hi).1]
  · have left : H - 202 * coverBound k * R ≤ (u : ℝ) * (unit k a * R) :=
      (div_le_iff₀ pos).mp (Int.le_ceil _)
    have width : 404 * (coverBound k : ℝ) ≤ (span k a : ℝ) * unit k a :=
      (div_le_iff₀ hb).mp (Nat.le_ceil _)
    have bound : (j : ℝ) ≤ (u : ℝ) + (span k a : ℝ) := by
      apply le_of_mul_le_mul_right _ pos
      unfold height at hi
      linarith only [left, mul_le_mul_of_nonneg_right width hr.le, (abs_le.mp hi).2]
    change j ≤ u + (span k a : ℤ)
    exact_mod_cast bound

/-- A target interpolated level at its natural scale is represented
to precision `a R / 200` by a marker of the chosen color. -/
theorem indices_approx (k c : ℕ) (ha : 0 < a) (small : a ≤ 1 / 4) (hr : 0 < R)
    (motion : |h - H| ≤ coverBound k * R)
    (lo : 100 * coverBound k * R ≤ |v - h|) (hi : |v - h| ≤ 200 * coverBound k * R) :
    ∃ j ∈ indices k a R H c, |height k a R j - v| ≤ (a / 200) * R := by
  obtain ⟨j, index, close⟩ := index_below k c ha hr v
  change |height k a R j - v| ≤ _ at close
  have e : |height k a R j - v| ≤ coverBound k * R :=
    close.trans (mul_le_mul_of_nonneg_right (by linarith only [small, cover_pos k]) hr.le)
  refine ⟨j, indices_mem ha hr index ?_ ?_, close⟩
  · have h1 := abs_sub_le v (height k a R j) h
    have h2 := abs_sub_le (height k a R j) H h
    rw [abs_sub_comm v (height k a R j)] at h1
    rw [abs_sub_comm H] at h2
    linarith only [h1, h2, e, motion, lo]
  · linarith only [abs_sub_le (height k a R j) v H, abs_sub_le v h H, e, motion, hi]

#print axioms indices_count
#print axioms indices_spec
#print axioms indices_mem
#print axioms indices_approx

end GNRS.Width
