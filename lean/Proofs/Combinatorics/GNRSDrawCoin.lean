import Proofs.Combinatorics.GNRSDraw
import Mathlib.Algebra.BigOperators.Field

/-!
# Centering a weighted bit process with one fair coin

At one index of §§9–10 of `Research/GNRSChangingLengths.md`, retain
the entire random function with probability one half and subtract its
new mean. Even after adding an arbitrary constant to a difference,
the two values across this fair coin are separated by the original
absolute difference. Their average absolute value is at least half that
separation. Thus the second masking coin in (21) can be omitted.
-/

noncomputable section
namespace GNRS.Draw
open Finset

variable {V : Type*} (P : Draw V) {v z : V} {d : ℝ}

/-- The same masking coin for every vertex, independent of the draw. -/
def coin : Draw V where
  Ω := P.Ω × Bool
  finite := inferInstance
  w i := P.w i.1 / 2
  pos i := div_nonneg (P.pos _) (by norm_num)
  total := by
    rw [Fintype.sum_prod_type]
    simpa only [Fintype.sum_bool, add_halves] using P.total
  f i x := (if i.2 then P.f i.1 x else 0) - P.mean x / 2

lemma coin_mean (v : V) : P.coin.mean v = 0 := by
  change (∑ i : P.Ω × Bool,
    P.w i.1 / 2 * ((if i.2 then P.f i.1 v else 0) - P.mean v / 2)) = 0
  rw [Fintype.sum_prod_type]
  have h (i : P.Ω) :
      (∑ b : Bool, P.w i / 2 * ((if b then P.f i v else 0) - P.mean v / 2)) =
        (P.w i * P.f i v - P.w i * P.mean v) / 2 := by
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte]
    ring
  simp only [h]
  rw [← sum_div, sum_sub_distrib, ← sum_mul, P.total, one_mul, mean, sub_self, zero_div]

lemma coin_zero (hv : ∀ i, P.f i v = 0) (i : P.coin.Ω) : P.coin.f i v = 0 := by
  change (if i.2 then P.f i.1 v else 0) - P.mean v / 2 = 0
  simp [hv, P.mean_zero hv]

/-- Subtracting the exact mean costs at most half the bound on expected
absolute variation. This gives a factor two on an oriented edge. -/
theorem coin_step (hd : 0 ≤ d) (h : ∀ i, P.f i v - P.f i z ≤ d)
    (hv : P.variation v z ≤ 2 * d) (i : P.coin.Ω) :
    P.coin.f i v - P.coin.f i z ≤ 2 * d := by
  have hm := (abs_le.mp ((P.mean_bound v z).trans hv)).1
  change (if i.2 then P.f i.1 v else 0) - P.mean v / 2 -
    ((if i.2 then P.f i.1 z else 0) - P.mean z / 2) ≤ 2 * d
  split <;> linarith only [hm, hd, h i.1]

/-- Condition on the entire unmasked draw. The two offsets differ by
its value, so the triangle inequality keeps half of that value. -/
theorem coin_gain (v z : V) : P.coin.Gain v z (P.variation v z / 2) := by
  intro t
  change _ ≤ ∑ i : P.Ω × Bool, P.w i.1 / 2 *
    |t + ((if i.2 then P.f i.1 v else 0) - P.mean v / 2 -
      ((if i.2 then P.f i.1 z else 0) - P.mean z / 2))|
  rw [variation_eq, sum_div, Fintype.sum_prod_type]
  apply sum_le_sum
  intro i _
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte]
  let a := t + (P.f i v - P.mean v / 2 - (P.f i z - P.mean z / 2))
  let b := t + (0 - P.mean v / 2 - (0 - P.mean z / 2))
  have h : |P.f i v - P.f i z| ≤ |a| + |b| := by
    rw [show P.f i v - P.f i z = a - b by unfold a b; ring]
    exact abs_sub _ _
  unfold a b at h
  linarith only [mul_le_mul_of_nonneg_left h (P.pos i)]

#print axioms coin
#print axioms coin_mean
#print axioms coin_zero
#print axioms coin_step
#print axioms coin_gain

end GNRS.Draw
