import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Antipodal scalar differences on a Boolean cube

For the obstruction to prescribed heights on large clique minors, a
single scalar with unit edge increments has mean squared antipodal
increment at most the dimension. Split the cube with `Fin.consEquiv`.
The sum of the squares on two diagonals is at most the corresponding
sum on four sides. Two sides are edges, and the others are antipodal
pairs in smaller cubes. The argument also covers dimension zero.
-/

noncomputable section
namespace GNRS.Assembly.Cube
open Finset

/-- The n-dimensional Boolean cube with Mathlib's Hamming distance. -/
abbrev Point (n : ℕ) := Fin n → Bool

/-- The opposite vertex differs in every coordinate. -/
def antipode {n : ℕ} (x : Point n) : Point n := fun i => !(x i)

lemma opposite {n : ℕ} (x : Point n) : hammingDist x (antipode x) = n := by
  have diff (i : Fin n) : x i ≠ antipode x i := by
    unfold antipode
    cases x i <;> simp
  rw [hammingDist, filter_true_of_mem (fun i _ => diff i), card_univ, Fintype.card_fin]

/-- Add a first coordinate to select a slice. -/
private def front {n : ℕ} (b : Bool) (x : Point n) : Point (n+1) :=
  Fin.cons (α := fun _ => Bool) b x

private lemma anti_front {n : ℕ} (b : Bool) (x : Point n) :
    antipode (front b x) = front (!b) (antipode x) := by
  funext i
  cases i using Fin.cases <;> simp [front, antipode]

/-- The new coordinate adds exactly its mismatch indicator. -/
private lemma dist_front {n : ℕ} (b c : Bool) (x y : Point n) :
    hammingDist (front b x) (front c y) = (if b ≠ c then 1 else 0) + hammingDist x y := by
  simp only [hammingDist, card_filter]
  rw [Fin.sum_univ_succ]
  simp only [front, Fin.cons_zero, Fin.cons_succ]

/-- The unused square in the quadrilateral identity is
`(a - b - c + d)^2`. The two unit sides contribute at most two. -/
private lemma diagonals (a b c d : ℝ) (ab : |a - b| ≤ 1) (cd : |c - d| ≤ 1) :
    (a - d)^2 + (b - c)^2 ≤ (a - c)^2 + (b - d)^2 + 2 := by
  have small {u : ℝ} (hu : |u| ≤ 1) : u ^ 2 ≤ 1 := by
    simpa using (sq_le_sq.mpr (hu.trans (le_abs_self 1)))
  linarith only [small ab, small cd, sq_nonneg (a - b - c + d)]

/-- The mean square bound before dividing by the number of vertices. -/
theorem mean_square {n : ℕ} (f : Point n → ℝ)
    (hf : ∀ x y, hammingDist x y ≤ 1 → |f x - f y| ≤ 1) :
    ∑ x, (f x - f (antipode x))^2 ≤ (Fintype.card (Point n) : ℝ) * n := by
  induction n with
  | zero =>
    have same (x : Point 0) : antipode x = x := Subsingleton.elim ..
    simp [same]
  | succ n ih =>
    -- The edge hypothesis restricts to either slice.
    have slice (b : Bool) := ih (fun x => f (front b x)) (fun x y hxy =>
      hf _ _ (by simpa [dist_front] using hxy))
    have edge (x : Point n) : |f (front true x) - f (front false x)| ≤ 1 :=
      hf _ _ (by simp [dist_front])
    let e : Bool × Point n ≃ Point (n+1) := Fin.consEquiv (fun _ => Bool)
    have anti (b : Bool) (x : Point n) : antipode (e (b,x)) = front (!b) (antipode x) :=
      anti_front b x
    rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
    calc
      _ ≤ ∑ x : Point n, ((f (front true x) - f (front true (antipode x)))^2 +
          (f (front false x) - f (front false (antipode x)))^2 + 2) := by
        refine sum_le_sum fun x _ => ?_
        rw [anti, anti]
        exact diagonals _ _ _ _ (edge x) (edge (antipode x))
      _ ≤ _ := by
        rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
          ← Fintype.card_congr e, Fintype.card_prod, Fintype.card_bool]
        push_cast
        linarith only [slice true, slice false]

/-- In dimension `m*m`, every real scalar with increments of size at
most one along edges has mean antipodal difference at most `m`. -/
theorem mean {n m : ℕ} (hm : 0 < m) (hn : n = m*m) (f : Point n → ℝ)
    (hf : ∀ x y, hammingDist x y ≤ 1 → |f x - f y| ≤ 1) :
    ∑ x, |f x - f (antipode x)| ≤ (Fintype.card (Point n) : ℝ) * m := by
  have pos : 0 < (m : ℝ) := by exact_mod_cast hm
  apply le_of_mul_le_mul_left _ (show 0 < 2 * (m : ℝ) by linarith)
  rw [mul_sum]
  calc
    _ ≤ ∑ x, ((m : ℝ)^2 + (f x - f (antipode x))^2) := by
      -- The tangent bound for absolute value loses no constant here.
      refine sum_le_sum fun x _ => ?_
      have h := sq_nonneg ((m : ℝ) - |f x - f (antipode x)|)
      rw [sub_sq, sq_abs] at h
      linarith only [h]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
      have bound := mean_square f hf
      have eq : (n : ℝ) = m * (m : ℝ) := by exact_mod_cast hn
      rw [eq] at bound
      linarith only [bound]

#print axioms opposite
#print axioms anti_front
#print axioms dist_front
#print axioms diagonals
#print axioms mean_square
#print axioms mean

end GNRS.Assembly.Cube
