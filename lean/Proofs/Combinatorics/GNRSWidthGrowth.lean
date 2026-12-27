import Proofs.Combinatorics.GNRSWidthSelection
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Simultaneous choice of the slot and interval counts

We take `N=2^d` slots, tolerance `η=a/N` and the same scale-count
parameter `4d` for both selection and comparison. The record
bound is polynomial in `d` and the residual budget is linear in
`d`. Mathlib's exponential limit therefore pays both uniformly.
-/

noncomputable section
open scoped Classical Topology
namespace GNRS.Width
open Filter

/-- Use an additional mean pair to carry all fresh perturbations. -/
def blockSize (k : ℕ) : ℕ := 2 * (k + 1)

/-- Number of scalar ranks used by the selection book. -/
def axisBound (k m : ℕ) : ℕ := k * (k * (refCount m * refCount m))

theorem level_growth (m d : ℕ) (hd : 1 ≤ d) :
    levelCount m (4 * d) ≤ levelCount m 4 * d := by
  have h₁ := Nat.mul_le_mul_left (refCount m) hd
  have h₂ := Nat.mul_le_mul_left m hd
  unfold levelCount
  linarith only [h₁, h₂]

theorem record_growth (k m d : ℕ) (hd : 1 ≤ d) :
    recordCount k m (4 * d) ≤ recordCount k m 4 * d ^ (2 * axisBound k m) := by
  have bound : rankCount m (4 * d) ≤ rankCount m 4 * d ^ 2 := by
    have h := Nat.mul_le_mul (level_growth m d hd) (level_growth m d hd)
    have hd' := Nat.pow_le_pow_left hd 2
    unfold rankCount
    linarith only [h, hd']
  unfold recordCount axisBound
  rw [pow_mul d 2, ← mul_pow]
  exact Nat.pow_le_pow_left bound _

theorem dominate (C : ℝ) (r : ℕ) :
    ∀ᶠ d : ℕ in atTop, C * (d : ℝ)^r < (2 : ℝ)^d := by
  have t := (tendsto_pow_const_div_const_pow_of_one_lt r
    (by norm_num : (1 : ℝ) < 2)).const_mul C
  rw [mul_zero] at t
  filter_upwards [t.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with d hd
  change C * ((d : ℝ)^r / 2^d) < 1 at hd
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hd
  exact hd

/-- The desired number of slots exists, chosen before the graph,
the lengths, the cover and every random perturbation. -/
theorem sizes (k m reserve : ℕ) {M : ℝ} (hM : 1 ≤ M) (φ : ℝ) :
    ∃ d : ℕ, 8 ≤ (2 : ℝ)^d ∧ 100000 * φ ≤ (2 : ℝ)^d ∧
      reserve + recordCount k m (4*d) * (blockSize k - 1) < 2^d ∧
      (blockSize k : ℝ) * k * k * 2 * ((m * (4*d+1) + 1 : ℕ) : ℝ) *
        (600*M+1) ≤ (2 : ℝ)^d := by
  let C : ℝ := blockSize k * (k : ℝ) * k * 2 * (600*M+1)
  have cpos : 0 ≤ C := by
    have : 0 ≤ M := zero_le_one.trans hM
    unfold C
    positivity
  let r := 2 * axisBound k m
  let A := recordCount k m 4 * (blockSize k - 1)
  have all : ∀ᶠ d : ℕ in atTop,
      1 ≤ d ∧ 8 < (2 : ℝ)^d ∧ 100000 * φ < (2 : ℝ)^d ∧
      2 * (reserve : ℝ) < (2 : ℝ)^d ∧ 2 * A * (d : ℝ)^r < (2 : ℝ)^d ∧
      C * (5 * m + 1) * d < (2 : ℝ)^d := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), dominate 8 0, dominate (100000 * φ) 0,
      dominate (2 * reserve) 0, dominate (2 * A) r, dominate (C * (5 * m + 1)) 1]
      with d hd h8 hφ hr ha hc
    simp only [pow_zero, pow_one, mul_one] at h8 hφ hr hc
    exact ⟨hd, h8, hφ, hr, ha, hc⟩
  obtain ⟨d, hd, h8, hφ, hr, ha, hc⟩ := all.exists
  refine ⟨d, h8.le, hφ.le, ?_, ?_⟩
  · have count : reserve + A * d^r < 2^d := by
      exact_mod_cast (show (reserve : ℝ) + A * (d : ℝ)^r < (2 : ℝ)^d by
        linarith only [hr, ha])
    apply lt_of_le_of_lt _ count
    apply Nat.add_le_add_left
    unfold A r
    rw [mul_right_comm (recordCount k m 4)]
    exact Nat.mul_le_mul_right _ (record_growth k m d hd)
  · have bound : m * (4*d+1) + 1 ≤ (5*m+1)*d := by
      linarith only [hd, Nat.mul_le_mul_left m hd]
    have le : ((m * (4*d+1) + 1 : ℕ) : ℝ) ≤ (5 * (m : ℝ) + 1) * d := by
      exact_mod_cast bound
    have mul := mul_le_mul_of_nonneg_left le cpos
    unfold C at mul hc
    linarith only [mul, hc]

#print axioms level_growth
#print axioms record_growth
#print axioms dominate
#print axioms sizes

end GNRS.Width
