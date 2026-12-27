import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Independent marking of finite atoms

For (20) of `Research/GNRSChangingLengths.md`, work in units of the cell
diameter. A nonnegative atom of mass `t` is marked with probability
`1 - exp (-t)`. We compute the exact probability of missing one event
and then the probability that exactly one of two events is missed.
The latter uses the mass of their union, including common atoms once.
-/

noncomputable section
namespace GNRS.Marking
open Finset Real

variable {ι : Type*} [Fintype ι] (w : ι → ℝ) (A B : ι → Bool)

/-- Masses have already been divided by the cell diameter. -/
def mass := ∑ i, if A i then w i else 0

/-- Mass of the symmetric difference. -/
def diff := ∑ i, if A i = B i then 0 else w i

/-- Individual Bernoulli weights, also defined for zero mass. -/
def toss (t : ℝ) (b : Bool) := if b then 1 - exp (-t) else exp (-t)

/-- Product weights on the complete vector of marks. -/
def weight (s : ι → Bool) := ∏ i, toss (w i) (s i)

/-- No marked index belongs to the event. -/
def miss (s : ι → Bool) := decide (∀ i, A i = true → s i = false)

lemma miss_iff (s : ι → Bool) : miss A s = true ↔ ∀ i, A i = true → s i = false :=
  decide_eq_true_iff

lemma miss_anti (h : ∀ i, A i = true → B i = true) (s : ι → Bool) :
    miss B s = true → miss A s = true := by
  rw [miss_iff, miss_iff]
  exact fun hb i hi => hb i (h i hi)

lemma miss_join (s : ι → Bool) :
    miss (fun i => A i || B i) s = (miss A s && miss B s) := by
  apply Bool.eq_iff_iff.mpr
  simp only [miss_iff, Bool.or_eq_true, Bool.and_eq_true, or_imp, forall_and]

lemma weight_nonneg (hw : ∀ i, 0 ≤ w i) (s : ι → Bool) : 0 ≤ weight w s := by
  apply prod_nonneg
  intro i _
  unfold toss
  split
  · exact sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (hw i)))
  · exact (exp_pos _).le

lemma mass_nonneg (hw : ∀ i, 0 ≤ w i) : 0 ≤ mass w A := by
  apply sum_nonneg
  intro i _
  split
  · exact hw i
  · exact le_rfl

lemma mass_mono (hw : ∀ i, 0 ≤ w i) (h : ∀ i, A i = true → B i = true) :
    mass w A ≤ mass w B := by
  apply sum_le_sum
  intro i _
  by_cases ha : A i = true
  · simp only [ha, h i ha, ↓reduceIte, le_refl]
  · rw [ite_eq_right ha]
    split
    · exact hw i
    · exact le_rfl

/-- Count each exclusive atom once, and each shared atom zero times. -/
lemma mass_join :
    2 * mass w (fun i => A i || B i) - mass w A - mass w B = diff w A B := by
  unfold mass diff
  rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  cases hA : A i <;> cases hB : B i <;> simp [hA, hB] <;> ring

variable [DecidableEq ι]

lemma weight_total : ∑ s, weight w s = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (κ := fun _ => Bool)]
  apply prod_eq_one
  intro i _
  simp [toss]

/-- Restrict factors at indices belonging to the event to the outcome
`false`. All other factors still sum to one. -/
theorem miss_prob : (∑ s, if miss A s then weight w s else 0) = exp (-mass w A) := by
  let f (i : ι) (b : Bool) := if A i = true → b = false then toss (w i) b else 0
  have h (s : ι → Bool) :
      (if miss A s then weight w s else 0) = ∏ i, f i (s i) := by
    unfold f weight
    simp only [Fintype.prod_ite_zero, miss_iff]
  simp_rw [h]
  rw [← Fintype.prod_sum f, mass, ← sum_neg_distrib, Real.exp_sum]
  apply prod_congr rfl
  intro i _
  cases hA : A i <;> simp [f, hA, toss]

/-- Differing miss indicators are counted once by the two marginal
probabilities minus twice the probability of missing the union. -/
theorem miss_cost :
    (∑ s, if miss A s = miss B s then 0 else weight w s) =
      exp (-mass w A) + exp (-mass w B) - 2 * exp (-mass w (fun i => A i || B i)) := by
  rw [← miss_prob, ← miss_prob, ← miss_prob, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  rw [miss_join]
  cases miss A s <;> cases miss B s <;> simp
  ring

omit [DecidableEq ι] in
lemma mass_join_le (hw : ∀ i, 0 ≤ w i) :
    mass w (fun i => A i || B i) ≤ mass w A + mass w B := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  cases hA : A i <;> cases hB : B i <;> simp [hA, hB, hw i]

/-- Compare the exponentials at an event mass and the union mass using
the tangent line at zero in both directions. -/
lemma exp_gap {a u : ℝ} (ha : 0 ≤ a) (hau : a ≤ u) (hu : u ≤ 2) :
    exp (-2) * (u - a) ≤ exp (-a) - exp (-u) ∧ exp (-a) - exp (-u) ≤ u - a := by
  constructor
  · have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (u - a)) (exp_pos (-u)).le
    rw [← Real.exp_add, show -u + (u - a) = -a by ring] at h
    have lo : exp (-2) ≤ exp (-u) := exp_le_exp.mpr (neg_le_neg hu)
    linarith only [h, mul_le_mul_of_nonneg_right lo (sub_nonneg.mpr hau)]
  · have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a - u)) (exp_pos (-a)).le
    rw [← Real.exp_add, show -a + (a - u) = -u by ring] at h
    have up : exp (-a) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr ha)
    linarith only [h, mul_le_mul_of_nonneg_right up (sub_nonneg.mpr hau)]

/-- Quantitative comparison of the miss disagreement with the full
symmetric difference. No independence between the events is assumed. -/
theorem miss_bounds (hw : ∀ i, 0 ≤ w i) (ha : mass w A ≤ 1) (hb : mass w B ≤ 1) :
    exp (-2) * diff w A B ≤ (∑ s, if miss A s = miss B s then 0 else weight w s) ∧
      (∑ s, if miss A s = miss B s then 0 else weight w s) ≤ diff w A B := by
  let C := fun i => A i || B i
  have hc : mass w C ≤ 2 := by
    exact (mass_join_le w A B hw).trans (by linarith only [ha, hb])
  have ha' : mass w A ≤ mass w C := mass_mono w A C hw (by intro i hi; simp [C, hi])
  have hb' : mass w B ≤ mass w C := mass_mono w B C hw (by intro i hi; simp [C, hi])
  obtain ⟨la, ua⟩ := exp_gap (mass_nonneg w A hw) ha' hc
  obtain ⟨lb, ub⟩ := exp_gap (mass_nonneg w B hw) hb' hc
  rw [miss_cost, ← mass_join]
  unfold C at *
  constructor
  · linarith only [la, lb]
  · linarith only [ua, ub]

#print axioms miss_iff
#print axioms miss_anti
#print axioms miss_join
#print axioms weight_nonneg
#print axioms mass_nonneg
#print axioms mass_mono
#print axioms mass_join
#print axioms weight_total
#print axioms miss_prob
#print axioms miss_cost
#print axioms mass_join_le
#print axioms exp_gap
#print axioms miss_bounds

end GNRS.Marking
