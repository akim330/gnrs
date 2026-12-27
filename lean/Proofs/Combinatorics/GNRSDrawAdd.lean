import Proofs.Combinatorics.GNRSDraw

/-!
# Adding independent scalar functions

Expand the finite product sum in either order. Conditioning on one row
adds a fixed offset to the difference in the other law. As a result,
each lower bound in the sense of `Draw.Gain` survives the sum unchanged.
If one summand is constant on the chosen pair, even the expected
absolute difference of the other summand survives exactly.
-/

noncomputable section
namespace GNRS.Draw
open Finset

variable {V : Type*} (P Q : Draw V) {v z : V} {d : ℝ}

/-- Independent draws of the two summands. -/
def plus : Draw V where
  Ω := P.Ω × Q.Ω
  finite := inferInstance
  w r := P.w r.1 * Q.w r.2
  pos r := mul_nonneg (P.pos _) (Q.pos _)
  total := by rw [Fintype.sum_prod_type]; simp only [← mul_sum, Q.total, mul_one, P.total]
  f r v := P.f r.1 v + Q.f r.2 v

lemma plus_mean (v : V) : (P.plus Q).mean v = P.mean v + Q.mean v := by
  change (∑ r : P.Ω × Q.Ω, P.w r.1 * Q.w r.2 * (P.f r.1 v + Q.f r.2 v)) = _
  rw [Fintype.sum_prod_type]
  have h (i : P.Ω) : (∑ j, P.w i * Q.w j * (P.f i v + Q.f j v)) =
      P.w i * P.f i v + P.w i * Q.mean v := by
    simp only [mean, mul_add, sum_add_distrib, mul_assoc, ← mul_sum, ← sum_mul,
      Q.total, one_mul]
  simp only [h, sum_add_distrib, ← sum_mul, P.total, one_mul, mean]

/-- Hold the second row fixed and average over the first draw. -/
lemma spread_left (v z : V) (t : ℝ) :
    (P.plus Q).spread v z t = ∑ j, Q.w j * P.spread v z (t + (Q.f j v - Q.f j z)) := by
  change (∑ r : P.Ω × Q.Ω, P.w r.1 * Q.w r.2 *
    |t + (P.f r.1 v + Q.f r.2 v - (P.f r.1 z + Q.f r.2 z))|) = _
  rw [Fintype.sum_prod_type_right]
  apply sum_congr rfl
  intro j _
  rw [spread, mul_sum]
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [show t + (P.f i v + Q.f j v - (P.f i z + Q.f j z)) =
    t + (Q.f j v - Q.f j z) + (P.f i v - P.f i z) by ring]
  ring

/-- Hold the first row fixed and average over the second draw. -/
lemma spread_right (v z : V) (t : ℝ) :
    (P.plus Q).spread v z t = ∑ i, P.w i * Q.spread v z (t + (P.f i v - P.f i z)) := by
  change (∑ r : P.Ω × Q.Ω, P.w r.1 * Q.w r.2 *
    |t + (P.f r.1 v + Q.f r.2 v - (P.f r.1 z + Q.f r.2 z))|) = _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [spread, mul_sum]
  apply sum_congr rfl
  intro j _
  dsimp only
  rw [show t + (P.f i v + Q.f j v - (P.f i z + Q.f j z)) =
    t + (P.f i v - P.f i z) + (Q.f j v - Q.f j z) by ring, mul_assoc]

lemma gain_left (h : P.Gain v z d) : (P.plus Q).Gain v z d := by
  intro t
  rw [spread_left]
  exact (show d = ∑ i, Q.w i * d by rw [← sum_mul, Q.total, one_mul]).le.trans
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (Q.pos i))

lemma gain_right (h : Q.Gain v z d) : (P.plus Q).Gain v z d := by
  intro t
  rw [spread_right]
  exact (show d = ∑ i, P.w i * d by rw [← sum_mul, P.total, one_mul]).le.trans
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (P.pos i))

lemma variation_left (h : ∀ i, Q.f i v = Q.f i z) :
    (P.plus Q).variation v z = P.variation v z := by
  simp only [variation, spread_left, h, sub_self, add_zero, ← sum_mul, Q.total, one_mul]

lemma variation_right (h : ∀ i, P.f i v = P.f i z) :
    (P.plus Q).variation v z = Q.variation v z := by
  simp only [variation, spread_right, h, sub_self, add_zero, ← sum_mul, P.total, one_mul]

#print axioms plus
#print axioms plus_mean
#print axioms spread_left
#print axioms spread_right
#print axioms gain_left
#print axioms gain_right
#print axioms variation_left
#print axioms variation_right

end GNRS.Draw
