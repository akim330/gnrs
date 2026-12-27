import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The repeated-averaging bound for slots

The list bound `lem:list` used in §§7–8 of `Papers/gnrs-article.tex`.
For one scalar observable (value or increment), protect every subset
sum by a quadratic in its size. The curvature pays for the errors on
a proper subset of the updated slots. The entire updated set has
unchanged sum. This works at zero error and at distance zero as well.
-/

noncomputable section
namespace GNRS.Assembly.Slots
open Finset Relation

variable {I : Type*} [Fintype I] {a A : ℝ} {f g : I → ℝ}

/-- Scalar subset invariant after any number of updates. -/
def Bound (a : ℝ) (f : I → ℝ) : Prop :=
  (∑ i, f i) = 0 ∧ ∀ S : Finset I, ∑ i ∈ S, f i ≤
    (S.card : ℝ) * ((Fintype.card I : ℝ) - S.card) * a

/-- One update, with mean represented without dividing by a possibly
zero size. Only the upper bound on each new entry is used here. -/
def Step (a : ℝ) (f g : I → ℝ) : Prop :=
  ∃ (U : Finset I) (m : ℝ), (∀ i ∉ U, g i = f i) ∧
    (∑ i ∈ U, f i) = U.card * m ∧ (∑ i ∈ U, g i) = U.card * m ∧
    ∀ i ∈ U, g i ≤ m + a

/-- The old bounds on the unchanged subset and on its union with all
updated entries imply the new bound. Here `t` of the `n` updated
entries occur in the subset, and `j` unchanged ones. -/
private lemma interpolate {j t n N x m : ℝ} (ha : 0 ≤ a)
    (ht : 0 ≤ t) (gap : t + 1 ≤ n)
    (left : x ≤ j * (N-j) * a)
    (right : x + n*m ≤ (j+n) * (N-(j+n)) * a) :
    x + t * (m+a) ≤ (j+t) * (N-(j+t)) * a := by
  have hn : 0 < n := by linarith
  apply le_of_mul_le_mul_left _ hn
  have budget := mul_nonneg (mul_nonneg (mul_nonneg hn.le ht) ha)
    (show 0 ≤ n-t-1 by linarith)
  linarith only [budget,mul_le_mul_of_nonneg_left left (show 0 ≤ n-t by linarith),
    mul_le_mul_of_nonneg_left right ht]

/-- The invariant is stable under arbitrary choices of the updated
subset, including the empty set. -/
theorem Bound.step (hf : Bound a f) (ha : 0 ≤ a) (step : Step a f g) : Bound a g := by
  classical
  obtain ⟨U,m,off,old,new,near⟩ := step
  have same (S : Finset I) : ∑ i ∈ S \ U, g i = ∑ i ∈ S \ U, f i :=
    sum_congr rfl fun i hi => off i (mem_sdiff.mp hi).2
  have full (S : Finset I) (sub : U ⊆ S) : ∑ i ∈ S, g i = ∑ i ∈ S, f i := by
    rw [← sum_sdiff sub, ← sum_sdiff sub (f := f), same S, old, new]
  refine ⟨(full _ (subset_univ _)).trans hf.1, fun S => ?_⟩
  by_cases sub : U ⊆ S
  · exact (full S sub).le.trans (hf.2 S)
  have strict : S ∩ U ⊂ U := Finset.ssubset_iff_subset_ne.mpr
    ⟨inter_subset_right, fun eq => sub (inter_eq_right.mp eq)⟩
  have gap : ((S ∩ U).card : ℝ) + 1 ≤ U.card := by
    exact_mod_cast Nat.succ_le_of_lt (card_lt_card strict)
  have upper := hf.2 ((S \ U) ∪ U)
  rw [sum_union sdiff_disjoint, old, card_union_of_disjoint sdiff_disjoint,
    Nat.cast_add] at upper
  have mid := interpolate ha (Nat.cast_nonneg _) gap (hf.2 (S \ U)) upper
  rw [← Nat.cast_add,card_sdiff_add_card_inter] at mid
  have split : ∑ i ∈ S, g i = ∑ i ∈ S \ U, g i + ∑ i ∈ S ∩ U, g i := by
    rw [← sum_union (disjoint_sdiff_inter S U), sdiff_union_inter]
  rw [split,same]
  apply le_trans _ mid
  apply add_le_add le_rfl
  simpa only [sum_const,nsmul_eq_mul] using
    (sum_le_sum (s := S ∩ U) (fun i hi => near i (mem_inter.mp hi).2))

#print axioms Bound.step

/-- Every coordinate is bounded in absolute value. Apply the invariant
to the singleton and its complement and use vanishing total sum. -/
theorem Bound.entry (hf : Bound a f) (i : I) :
    |f i| ≤ ((Fintype.card I : ℝ) - 1) * a := by
  classical
  apply abs_le.mpr
  constructor
  · have rem := hf.2 (univ.erase i)
    have split := sum_erase_add _ f (mem_univ i)
    rw [hf.1] at split
    have size : ((univ.erase i).card : ℝ) = (Fintype.card I : ℝ) - 1 := by
      rw [card_erase_of_mem (mem_univ i),card_univ,
        Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), Nat.cast_one]
    rw [size] at rem
    linarith only [split,rem]
  · simpa using hf.2 {i}

/-- Initial data and induction over finitely many updates. -/
theorem repeated (ha : 0 ≤ a) (steps : ReflTransGen (Step a) 0 f) : Bound a f := by
  induction steps with
  | refl =>
    refine ⟨by simp, fun S => ?_⟩
    have size : (S.card : ℝ) ≤ Fintype.card I := by exact_mod_cast card_le_univ S
    simp only [Pi.zero_apply, sum_const_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr size)) ha
  | tail _ e ih => exact ih.step ha e

variable {V : Type*} [PseudoMetricSpace V] {F : I → V → ℝ}

/-- Simultaneous scalar-function update. The differences from the
common mean sum to zero and are bounded in magnitude and slope.
Unchanged slots, including any frozen slots, keep their entries. -/
def Update (a A : ℝ) (F H : I → V → ℝ) : Prop :=
  ∃ (U : Finset I) (m : V → ℝ),
    (∀ i ∉ U, H i = F i) ∧
    (∀ x, ∑ i ∈ U, F i x = U.card * m x) ∧
    (∀ x, ∑ i ∈ U, H i x = U.card * m x) ∧
    (∀ i ∈ U, ∀ x, |H i x - m x| ≤ A) ∧
    ∀ i ∈ U, ∀ x y, |(H i x - m x) - (H i y - m y)| ≤ a * dist x y

/-- `lem:list` including both the uniform magnitude and Lipschitz
bounds. Each branch may make its own choices of updated slots. -/
theorem list_bound (ha : 0 ≤ a) (hA : 0 ≤ A) (steps : ReflTransGen (Update a A) 0 F) :
    (∀ x, ∑ i, F i x = 0) ∧
    (∀ i x, |F i x| ≤ ((Fintype.card I : ℝ) - 1) * A) ∧
    ∀ i x y, |F i x - F i y| ≤ ((Fintype.card I : ℝ) - 1) * a * dist x y := by
  have val (x : V) : Bound A (fun i => F i x) := by
    apply repeated hA
    refine ReflTransGen.lift (fun H : I → V → ℝ => fun i => H i x) ?_ _ _ steps
    rintro G H ⟨U,m,off,old,new,size,_⟩
    exact ⟨U,m x,fun i hi => congrFun (off i hi) x,old x,new x,fun i hi =>
      by linarith only [(abs_le.mp (size i hi x)).2]⟩
  refine ⟨fun x => (val x).1, fun i x => (val x).entry i, ?_⟩
  intro i x y
  have inc : ReflTransGen (Step (a * dist x y)) 0 (fun j => F j x - F j y) := by
    let diff (H : I → V → ℝ) (j : I) := H j x - H j y
    have zero : diff 0 = 0 := by funext j; simp [diff]
    rw [← zero]
    refine ReflTransGen.lift diff ?_ _ _ steps
    rintro G H ⟨U,m,off,old,new,_,slope⟩
    refine ⟨U,m x - m y,fun j hj => by simp only [diff,off j hj],?_,?_,?_⟩
    · simp only [diff,sum_sub_distrib,old,mul_sub]
    · simp only [diff,sum_sub_distrib,new,mul_sub]
    · intro j hj
      change H j x - H j y ≤ _
      linarith only [(abs_le.mp (slope j hj x y)).2]
  rw [mul_assoc]
  exact (repeated (mul_nonneg ha dist_nonneg) inc).entry i

#print axioms Bound.entry
#print axioms repeated
#print axioms list_bound
end GNRS.Assembly.Slots
