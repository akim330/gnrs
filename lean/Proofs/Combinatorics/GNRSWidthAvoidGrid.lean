import Proofs.Combinatorics.GNRSWidthTrial
import Mathlib.Order.Interval.Finset.Fin

/-!
# Avoiding moving targets on finite grids

The grid in `eq:gridavoid` of `Papers/gnrs-article.tex` is represented by
a `Trial` on `n + 2` points, to include both endpoints even at `n = 0`.
The count uses the extreme bad indices as in
`GNRS.Column.Separation.grid_count`. A lower bound on the expansion of
the scalar comparison suffices, including either sign of an affine slope.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width.Avoid
open Finset

variable {n : ℕ} {δ c l : ℝ} {f : ℝ → ℝ}

/-- The fresh grid coefficient, before translating the launch grid by one. -/
def point (i : Fin (n + 2)) : ℝ := (i.val : ℝ) / (n + 1)

lemma unit_point (i : Fin (n + 2)) : point i ∈ Set.Icc (0:ℝ) 1 := by
  unfold point
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity : 0 < (n:ℝ) + 1), one_mul]
  exact_mod_cast Nat.le_of_lt_succ i.isLt

/-- The uniform draw on this grid. -/
def grid (n : ℕ) : Trial ℝ where
  Ω := Fin (n + 2)
  finite := inferInstance
  w _ := ((n:ℝ) + 2)⁻¹
  pos _ := by positivity
  total := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  val := point

theorem grid_unit (n : ℕ) : (grid n).All (· ∈ Set.Icc (0:ℝ) 1) := unit_point

/-- Lower expansion of the comparison as a function of one fresh draw. -/
def Stretch (c l : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1, c*l*|u-v| ≤ |f u - f v|

theorem affine {a : ℝ} (slope : c*l ≤ |a|)
    (eq : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1, f u - f v = a * (u-v)) :
    Stretch c l f := by
  intro u hu v hv
  rw [eq u hu v hv, abs_mul]
  exact mul_le_mul_of_nonneg_right slope (abs_nonneg _)

/-- A bad comparison covers an interval of grid indices of length at most
`4δ/c` times the number of subintervals. -/
theorem count (n : ℕ) (hδ : 0 < δ) (hc : 0 < c) (hl : 0 < l) (expand : Stretch c l f) :
    (#{i : Fin (n + 2) | |f (point i)| < 2*δ*l} : ℝ) ≤ (4*δ/c)*(n+1)+1 := by
  let S : Finset _ := {i : Fin (n + 2) | |f (point i)| < 2*δ*l}
  change (S.card : ℝ) ≤ _
  rcases S.eq_empty_or_nonempty with eq | ne
  · rw [eq, card_empty, Nat.cast_zero]
    positivity
  let a := S.min' ne
  let b := S.max' ne
  have ma : a ∈ S := S.min'_mem _
  have mb : b ∈ S := S.max'_mem _
  have cover : S ⊆ Icc a b := fun i hi => mem_Icc.mpr ⟨S.min'_le i hi, S.le_max' i hi⟩
  have size := card_le_card cover
  rw [Fin.card_Icc] at size
  have ab : a.val ≤ b.val := (mem_Icc.mp (cover mb)).1
  have num : (S.card : ℝ) + (a.val : ℝ) ≤ (b.val : ℝ) + 1 := by
    exact_mod_cast (show S.card + a.val ≤ b.val + 1 from by omega)
  have bound := (expand _ (unit_point b) _ (unit_point a)).trans (abs_sub _ _)
  have step : point b - point a ≤ 4*δ/c := by
    rw [le_div_iff₀ hc]
    apply le_of_mul_le_mul_left _ hl
    linarith only [bound, (mem_filter.mp ma).2, (mem_filter.mp mb).2,
      mul_le_mul_of_nonneg_left (le_abs_self (point b - point a)) (mul_pos hc hl).le]
  rw [point, point, ← sub_div, div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)] at step
  linarith only [num, step]

/-- Failure probability for one comparison, allowing an arbitrary intercept. -/
theorem failure (n : ℕ) (hδ : 0 < δ) (hc : 0 < c) (hl : 0 < l) (expand : Stretch c l f) :
    (grid n).E (fun u => if |f u| < 2*δ*l then 1 else 0) ≤ 4*δ/c + 1/(n+2) := by
  change (∑ i : Fin (n + 2), ((n:ℝ)+2)⁻¹ * (if |f (point i)| < 2*δ*l then 1 else 0)) ≤ _
  rw [← mul_sum, sum_boole, inv_mul_le_iff₀ (by positivity : 0 < (n:ℝ)+2), mul_add,
    mul_div_cancel₀ _ (by positivity : (n:ℝ)+2 ≠ 0)]
  linarith only [count n hδ hc hl expand, show 0 ≤ 4*δ/c by positivity]

/-- Simultaneous avoidance. The forbidden targets may move with the fresh
draw, provided each comparison still has the required expansion. -/
theorem many {I : Type*} (n : ℕ) (s : Finset I) (hδ : 0 < δ) (hc : 0 < c) (hl : 0 < l)
    (F : I → ℝ → ℝ) (expand : ∀ i ∈ s, Stretch c l (F i))
    (good : ℝ → Prop)
    (cover : ∀ u ∈ Set.Icc (0:ℝ) 1, (∀ i ∈ s, 2*δ*l ≤ |F i u|) → good u) :
    1 - (s.card:ℝ)*(4*δ/c + 1/(n+2)) ≤
      (grid n).E (fun u => if good u then 1 else 0) := by
  let fail (i : I) (u : ℝ) : ℝ := if |F i u| < 2*δ*l then 1 else 0
  have bound : (grid n).E (fun u => ∑ i ∈ s, fail i u) ≤
      (s.card:ℝ)*(4*δ/c + 1/(n+2)) := by
    rw [Trial.sum]
    exact (sum_le_sum (fun i hi => failure n hδ hc hl (expand i hi))).trans_eq
      (by rw [sum_const, nsmul_eq_mul])
  refine (sub_le_sub_left bound 1).trans ?_
  conv_lhs => rw [← (grid n).const 1, ← Trial.minus]
  apply Trial.mono
  intro j
  let u := (grid n).val j
  have nn (i : I) (_ : i ∈ s) : 0 ≤ fail i u := by unfold fail; split <;> simp
  change 1 - ∑ i ∈ s, fail i u ≤ if good u then 1 else 0
  split
  · exact sub_le_self _ (sum_nonneg nn)
  · rename_i bad
    have missed : ¬∀ i ∈ s, 2*δ*l ≤ |F i u| := fun h => bad (cover u (grid_unit n j) h)
    push Not at missed
    obtain ⟨i,hi,h⟩ := missed
    have low := single_le_sum nn hi
    rw [show fail i u = 1 from ite_eq_left h] at low
    exact sub_nonpos.mpr low

#print axioms unit_point
#print axioms grid_unit
#print axioms affine
#print axioms count
#print axioms failure
#print axioms many

end GNRS.Width.Avoid
