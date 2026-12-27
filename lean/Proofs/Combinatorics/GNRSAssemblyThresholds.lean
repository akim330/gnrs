import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Monotone columns of an oriented cut

For the application of assembly to every weighting, we test the core
height hypothesis on a product. Along each vertical line a positive
row has a single final segment of ones. The number of ones is a real
scalar on the base, as in §1 of `Research/GNRSHeightProducts.md`.
-/

noncomputable section
namespace GNRS.Assembly.Columns
open Finset

variable {n : ℕ} {p q : Fin n → Bool}

/-- Length of the active segment, allowing both constant columns. -/
def count (p : Fin n → Bool) : ℝ := ∑ t, if p t then 1 else 0

/-- An earlier one in the first column forces a later one in the
second. Matching all levels except the last loses at most one. -/
lemma shift (step : ∀ i j, i < j → p i ≤ q j) : count p ≤ count q + 1 := by
  cases n with
  | zero => simp [count]
  | succ n =>
    have one (a b : Bool) (h : a ≤ b) :
        (if a then (1 : ℝ) else 0) ≤ (if b then 1 else 0) := by
      cases a <;> cases b <;> simp_all [Bool.le_iff_imp]
    have pair := sum_le_sum (s := univ) fun i (_ : i ∈ (univ : Finset (Fin n))) =>
      one _ _ (step i.castSucc i.succ (by simp [Fin.lt_def]))
    unfold count
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun j => if q j then (1 : ℝ) else 0)]
    have last : (if p (Fin.last n) then (1 : ℝ) else 0) ≤ 1 := by split <;> norm_num
    have first : 0 ≤ (if q 0 then (1 : ℝ) else 0) := by split <;> norm_num
    linarith only [pair,last,first]

/-- Any two final segments of the same chain are comparable. -/
lemma nested (hp : Monotone p) (hq : Monotone q) : p ≤ q ∨ q ≤ p := by
  by_cases h : p ≤ q
  · exact .inl h
  right
  obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ i, p i ≤ q i from h)
  intro j
  rcases le_total i j with ij | ji
  · exact (Bool.le_true _).trans (by
      rw [← show p i = true by cases he : p i <;> simp_all]
      exact hp ij)
  · exact (hq ji).trans (by
      rw [show q i = false by cases he : q i <;> simp_all]
      exact Bool.false_le _)

/-- In the ordered case each differing bit contributes the same sign. -/
lemma ordered (w : ℝ) (hpq : p ≤ q) :
    (∑ i, if p i = q i then 0 else w) = w * |count p - count q| := by
  have sub : count p ≤ count q := by
    apply sum_le_sum
    intro i _
    have h := hpq i
    cases he : p i <;> cases hf : q i <;> simp_all [Bool.le_iff_imp]
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr sub), count, count,
    ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  have h := hpq i
  cases he : p i <;> cases hf : q i <;> simp_all [Bool.le_iff_imp]

/-- The full horizontal cost on one row is exactly the absolute
difference of active lengths, multiplied by the row weight. -/
theorem charge (w : ℝ) (hp : Monotone p) (hq : Monotone q) :
    (∑ i, if p i = q i then 0 else w) = w * |count p - count q| := by
  rcases nested hp hq with le | ge
  · exact ordered w le
  · rw [abs_sub_comm]
    simpa only [eq_comm (a := _) (b := _)] using ordered w ge

#print axioms shift
#print axioms nested
#print axioms ordered
#print axioms charge
end GNRS.Assembly.Columns
