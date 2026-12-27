import Proofs.Combinatorics.GNRSMarking

/-!
# Ordered drop probability in the marking experiment

For `lem:hit` and `eq:hitdrop` of `Papers/gnrs-article.tex`, allow two
units of mass in each tested event and keep the two directions separate.
The event that the first set is hit and the second missed is the
difference of the events of missing the second and missing their union.
-/

noncomputable section
namespace GNRS.Marking
open Finset Real

variable {ι : Type*} [Fintype ι] (w : ι → ℝ) (A B : ι → Bool)

/-- The exclusive mass in the first event. -/
def loss := ∑ i, if A i = true ∧ B i = false then w i else 0

lemma loss_join : loss w A B = mass w (fun i => A i || B i) - mass w B := by
  unfold loss mass
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  cases ha : A i <;> cases hb : B i <;> simp [ha, hb]

/-- The exclusive event after marking has the exact exponential
difference prescribed by the two nested miss events. -/
lemma drop_probability [DecidableEq ι] :
    (∑ s, if miss B s = true ∧ miss A s = false then weight w s else 0) =
      exp (-mass w B) - exp (-mass w (fun i => A i || B i)) := by
  rw [← miss_prob, ← miss_prob, ← sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  rw [miss_join]
  cases miss A s <;> cases miss B s <;> simp

/-- An estimate uniform up to a total union mass of four. -/
lemma drop_gap {b u : ℝ} (hb : 0 ≤ b) (hbu : b ≤ u) (hu : u ≤ 4) :
    exp (-4) * (u - b) ≤ exp (-b) - exp (-u) ∧ exp (-b) - exp (-u) ≤ u - b := by
  constructor
  · have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (u - b)) (exp_pos (-u)).le
    rw [← Real.exp_add, show -u + (u - b) = -b by ring] at h
    have lo : exp (-4) ≤ exp (-u) := exp_le_exp.mpr (neg_le_neg hu)
    linarith only [h, mul_le_mul_of_nonneg_right lo (sub_nonneg.mpr hbu)]
  · have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b - u)) (exp_pos (-b)).le
    rw [← Real.exp_add, show -b + (b - u) = -u by ring] at h
    have up : exp (-b) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hb)
    linarith only [h, mul_le_mul_of_nonneg_right up (sub_nonneg.mpr hbu)]

/-- Each directional probability controls precisely the corresponding
exclusive mass, with no factor depending on the number of atoms. -/
theorem drop_bounds [DecidableEq ι] (hw : ∀ i, 0 ≤ w i) (ha : mass w A ≤ 2) (hb : mass w B ≤ 2) :
    exp (-4) * loss w A B ≤
      (∑ s, if miss B s = true ∧ miss A s = false then weight w s else 0) ∧
    (∑ s, if miss B s = true ∧ miss A s = false then weight w s else 0) ≤ loss w A B := by
  rw [drop_probability, loss_join]
  exact drop_gap (mass_nonneg w B hw)
    (mass_mono w B _ hw (fun i hi => by simp [hi]))
    ((mass_join_le w A B hw).trans (by linarith only [ha, hb]))

#print axioms loss_join
#print axioms drop_probability
#print axioms drop_gap
#print axioms drop_bounds

end GNRS.Marking
