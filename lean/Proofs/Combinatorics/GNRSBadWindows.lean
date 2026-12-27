import Proofs.Combinatorics.GNRSAffineEnergy
import Proofs.Combinatorics.GNRSRecordBlocks
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Charging failures of the affine tests on a walk

In §5 of `Research/GNRSChangingLengths.md`, the tests at scale `2^j` start
at radius `32 * 2^j` and halve it `K+n` times for bin `n`. We use the
actual chord as the affine comparison. This tests a sufficient condition
for the infimum in the manuscript, and the same square bound applies.

A failed test pays the whole bin weight. For a fixed test index, distinct
scales give distinct dyadic radii, so the integral of the squared errors
costs at most twelve times the walk length. There are `K+n+1` tests, and
the reciprocal squared tolerance contributes two further powers. The
geometric bin weights make this cubic loss summable.
-/

noncomputable section

open MeasureTheory Finset

namespace GNRS.Windows

open AffineEnergy RecordBlocks

/-- All the chord tests for one contraction at a center `t`. Fitting the
window and deciding which bins to test are separate geometric conditions. -/
def Good (F : ℝ → ℝ) (K j n : ℕ) (γ t : ℝ) : Prop :=
  ∀ k ∈ range (K + n + 1),
    chordError F ((2 : ℝ) ^ ((j : ℤ) + 5 - k)) t ≤ γ / (↑(K + n + 1 : ℕ) : ℝ)

/-- The bin weight divided by the square of the test tolerance. -/
private def weight (K n : ℕ) (γ : ℝ) : ℝ :=
  decay n / (γ / (↑(K + n + 1 : ℕ) : ℝ)) ^ 2

private lemma weight_nonneg (K n : ℕ) (γ : ℝ) : 0 ≤ weight K n γ :=
  div_nonneg (decay_pos n).le (sq_nonneg _)

/-- A measurable upper bound on the lost weight for a contraction on a
walk. Using all squared errors avoids selecting a witness measurably. -/
def penalty (F : ℝ → ℝ) (K j n : ℕ) (γ t : ℝ) : ℝ :=
  weight K n γ * ∑ k ∈ range (K + n + 1),
    chordError F ((2 : ℝ) ^ ((j : ℤ) + 5 - k)) t ^ 2

variable {F : ℝ → ℝ} {L γ t : ℝ} {K j n : ℕ}

/-- One failure covers the bin's entire dyadic weight. -/
theorem decay_le_penalty (hγ : 0 < γ) (bad : ¬ Good F K j n γ t) :
    decay n ≤ penalty F K j n γ t := by
  unfold Good at bad
  push Not at bad
  obtain ⟨k, hk, hfail⟩ := bad
  have htol : 0 < γ / (↑(K + n + 1 : ℕ) : ℝ) := by positivity
  calc
    decay n = weight K n γ * (γ / (↑(K + n + 1 : ℕ) : ℝ)) ^ 2 :=
      (div_mul_cancel₀ _ (pow_ne_zero 2 htol.ne')).symm
    _ ≤ penalty F K j n γ t := by
      refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg K n γ)
      exact ((sq_le_sq₀ htol.le (chordError_nonneg _ _ _)).mpr hfail.le).trans
        (single_le_sum (f := fun i : ℕ =>
          chordError F ((2 : ℝ) ^ ((j : ℤ) + 5 - i)) t ^ 2)
          (fun _ _ => sq_nonneg _) hk)

theorem penalty_nonneg (F : ℝ → ℝ) (K j n : ℕ) (γ t : ℝ) :
    0 ≤ penalty F K j n γ t :=
  mul_nonneg (weight_nonneg K n γ) (sum_nonneg fun _ _ => sq_nonneg _)

theorem integrable_penalty (h : OnWalk F L) (K j n : ℕ) (γ : ℝ) :
    Integrable (penalty F K j n γ) := by
  exact (integrable_finsetSum (range (K + n + 1))
    (f := fun (k : ℕ) (t : ℝ) => chordError F ((2 : ℝ) ^ ((j : ℤ) + 5 - k)) t ^ 2)
    (fun _ _ => integrable_chordError_sq h (by positivity))).const_mul (weight K n γ)

/-- For a fixed depth `k`, shifting the integer exponent by `5-k`
preserves distinctness even when the radii drop below one. -/
private lemma shifted_sum (h : OnWalk F L) (J : Finset ℕ) (k : ℕ) :
    (∑ j ∈ J, ∫ t, chordError F ((2 : ℝ) ^ ((j : ℤ) + 5 - k)) t ^ 2) ≤ 12 * L := by
  have hs := finite_chordError_sq h (J.image fun j : ℕ => (j : ℤ) + 5 - k)
  have hinj : Function.Injective (fun j : ℕ => (j : ℤ) + 5 - k) := by
    intro a b hab
    dsimp only at hab
    omega
  rw [sum_image hinj.injOn] at hs
  exact hs

/-- Cost per unit length of all scales in one bin. -/
private def binCost (K : ℕ) (γ : ℝ) (n : ℕ) : ℝ :=
  weight K n γ * ((↑(K + n + 1 : ℕ) : ℝ) * 12)

private lemma binCost_nonneg (K : ℕ) (γ : ℝ) (n : ℕ) : 0 ≤ binCost K γ n :=
  mul_nonneg (weight_nonneg K n γ) (by positivity)

/-- At a given bin, sum first over scales for each test depth. -/
private lemma sum_scales (h : OnWalk F L) (J : Finset ℕ) (K n : ℕ) (γ : ℝ) :
    (∑ j ∈ J, ∫ t, penalty F K j n γ t) ≤ binCost K γ n * L := by
  have hInt (j : ℕ) :
      (∫ t, penalty F K j n γ t) = weight K n γ * ∑ k ∈ range (K + n + 1),
        ∫ t, chordError F ((2 : ℝ) ^ ((j : ℤ) + 5 - k)) t ^ 2 := by
    unfold penalty
    rw [integral_const_mul, integral_finsetSum]
    exact fun _ _ => integrable_chordError_sq h (by positivity)
  simp_rw [hInt]
  unfold binCost
  rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg K n γ)
  simpa only [card_range, nsmul_eq_mul] using
    sum_le_card_nsmul (range (K + n + 1)) _ (12 * L) (fun k _ => shifted_sum h J k)

/-- Shift the summable sequence `m^3 / 2^m` by `K+1`. The shift of
its exponential factor is compensated by the fixed factor `2^(K+1)`. -/
private lemma summable_binCost (K : ℕ) (hγ : 0 < γ) : Summable (binCost K γ) := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one 3
    (show ‖(2 : ℝ)⁻¹‖ < 1 by norm_num)
  have ht := (summable_nat_add_iff (K + 1)).mpr hs
  refine (ht.mul_right ((2 : ℝ) ^ (K + 1) * 12 / γ ^ 2)).congr ?_
  intro n
  unfold binCost weight decay scale
  rw [pow_add, inv_pow, inv_pow, show n + (K + 1) = K + n + 1 by omega]
  have hp : 0 < (↑(K + n + 1 : ℕ) : ℝ) := by positivity
  field_simp

/-- Total cost per unit length for one contraction, independent of the
walk and of the finite sets of scales and bins. -/
def budget (K : ℕ) (γ : ℝ) : ℝ := ∑' n, binCost K γ n

theorem budget_nonneg (K : ℕ) (γ : ℝ) : 0 ≤ budget K γ :=
  tsum_nonneg (binCost_nonneg K γ)

/-- The full affine failure estimate, including empty scale and bin sets
and walks of length zero. -/
theorem sum_integral_penalty_le (h : OnWalk F L) (K : ℕ) (hγ : 0 < γ)
    (J N : Finset ℕ) :
    (∑ j ∈ J, ∑ n ∈ N, ∫ t, penalty F K j n γ t) ≤ budget K γ * L := by
  rw [sum_comm]
  refine (sum_le_sum (fun n _ => sum_scales h J K n γ)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right
    ((summable_binCost K hγ).sum_le_tsum N fun n _ => binCost_nonneg K γ n)
    h.length_nonneg

#print axioms decay_le_penalty
#print axioms penalty_nonneg
#print axioms integrable_penalty
#print axioms budget_nonneg
#print axioms sum_integral_penalty_le

end GNRS.Windows
