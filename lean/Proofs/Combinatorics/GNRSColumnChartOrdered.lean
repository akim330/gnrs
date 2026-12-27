import Proofs.Combinatorics.GNRSColumnChartVertical

/-!
# The ordered increment has a uniform Lipschitz bound

This is the increment estimate in `secondary.tex`, lines 175–222.
We prove the scalar bound for the actual trapezoid by using the small
transverse magnitude on its steep initial ramp. The transverse field
remains fixed during the life of one ordered identifier, so at a pair
of points at most two scheduled scales can contribute to the difference.
-/

noncomputable section
namespace GNRS.Column.Ordered
open Finset

/-- Multiply the change of the cutoff by the smaller transverse
magnitude. The potentially large coefficient 2·10¹⁰ occurs only if
the smaller magnitude is at most 10⁻¹⁰. -/
lemma cutoff {u v : ℝ} (huv : u ≤ v) :
    u * |trapezoid u - trapezoid v| ≤ 5 * (v - u) := by
  have diff : |(10 - u) / 2 - (10 - v) / 2| = (v - u) / 2 := by
    rw [show (10 - u) / 2 - (10 - v) / 2 = (v - u) / 2 by ring,
      abs_of_nonneg (by linarith)]
  rcases le_total u (1 / 10000000000) with low | high
  · have h : |trapezoid u - trapezoid v| ≤ 20000000000 * (v - u) := by
      refine (abs_max_sub_max_le_max ..).trans (max_le ?_ ?_)
      · rw [sub_self, abs_zero]; linarith
      refine (abs_min_sub_min_le_max ..).trans (max_le ?_ ?_)
      · rw [sub_self, abs_zero]; linarith
      refine (abs_min_sub_min_le_max ..).trans (max_le ?_ ?_)
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [diff]; linarith
    have h' := mul_le_mul low h (abs_nonneg _) (by norm_num)
    linarith
  have eq (w : ℝ) (hw : u ≤ w) :
      trapezoid w = max 0 (min 1 ((10 - w) / 2)) := by
    rw [trapezoid, ← min_assoc, min_eq_left (by linarith : 1 ≤ 20000000000 * w - 1)]
  rw [eq u le_rfl, eq v huv]
  rcases le_total u 10 with inside | outside
  · have h := abs_max_sub_max_le_max 0 (min 1 ((10 - u) / 2)) 0 (min 1 ((10 - v) / 2))
    have h' := abs_min_sub_min_le_max 1 ((10 - u) / 2) 1 ((10 - v) / 2)
    rw [sub_self, abs_zero] at h
    rw [sub_self, abs_zero, diff, max_eq_right (by linarith)] at h'
    exact (mul_le_mul inside (h.trans (max_le (by linarith) h')) (abs_nonneg _)
      (by norm_num)).trans (by linarith)
  · rw [max_eq_left ((min_le_right ..).trans (by linarith : (10 - u) / 2 ≤ 0)),
      max_eq_left ((min_le_right ..).trans (by linarith : (10 - v) / 2 ≤ 0)),
      sub_self, abs_zero, mul_zero]
    linarith

/-- Signed transverse amplitude before the distance-to-complement
factor. -/
def shape (s x : ℝ) := x * trapezoid (|x| / s)

lemma size {s : ℝ} (hs : 0 < s) (x : ℝ) : |shape s x| ≤ 10 * s := by
  by_cases zero : trapezoid (|x| / s) = 0
  · rw [shape, zero, mul_zero, abs_zero]; linarith
  obtain ⟨lo, hi⟩ := trapezoid_bounds (|x| / s)
  rw [shape, abs_mul, abs_of_nonneg lo]
  exact (mul_le_of_le_one_right (abs_nonneg _) hi).trans (trapezoid_support hs zero).2.le

/-- The raw ramp estimate after scaling back to original height units.
The bound works across zero and across support endpoints. -/
lemma shape_lip {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    |shape s x - shape s y| ≤ 6 * |x - y| := by
  wlog le : |x| ≤ |y| generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact this y x (le_of_not_ge le)
  have h := cutoff (div_le_div_of_nonneg_right le hs.le)
  rw [div_mul_eq_mul_div, ← sub_div, ← mul_div_assoc, div_le_div_iff_of_pos_right hs] at h
  have bound := abs_sub_abs_le_abs_sub y x
  rw [abs_sub_comm y x] at bound
  let a := trapezoid (|x| / s)
  let b := trapezoid (|y| / s)
  have eq : shape s x - shape s y = x * (a - b) + (x - y) * b := by
    dsimp [shape, a, b]
    ring
  obtain ⟨lo, hi⟩ := trapezoid_bounds (|y| / s)
  rw [eq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg lo]
  have last := mul_le_of_le_one_right (abs_nonneg (x - y)) hi
  dsimp [a, b]
  linarith only [h, bound, last]

/-- Changing the transverse coordinate costs 24 times distance and
changing the boundary factor costs a further ten. -/
lemma one {s d x y f g : ℝ} (hs : 0 < s) (transverse : |x - y| ≤ 4 * d)
    (lo : 0 ≤ f) (hi : f ≤ 1) (factor : s * |f - g| ≤ d) :
    |shape s x * f - shape s y * g| ≤ 34 * d := by
  rw [show shape s x * f - shape s y * g =
    (shape s x - shape s y) * f + shape s y * (f - g) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg lo]
  linarith only [transverse, shape_lip hs x y, factor,
    mul_le_of_le_one_right (abs_nonneg (shape s x - shape s y)) hi,
    mul_le_mul_of_nonneg_right (size hs y) (abs_nonneg (f - g))]

variable {S : Finset ℝ}

/-- At each point the same fixed transverse magnitude is tested at
every scheduled scale of this ordered identifier. -/
def support (S : Finset ℝ) (x : ℝ) := S.filter fun s => trapezoid (|x| / s) ≠ 0

lemma support_card (pos : ∀ s ∈ S, 0 < s)
    (gap : ∀ s ∈ S, ∀ t ∈ S, s < t → 200000000000 * s ≤ t)
    (x : ℝ) : (support S x).card ≤ 1 := by
  have unique (s : ℝ) (hs : s ∈ support S x) (t : ℝ) (ht : t ∈ support S x) : t ≤ s := by
    obtain ⟨h, h'⟩ := mem_filter.mp hs
    obtain ⟨k, k'⟩ := mem_filter.mp ht
    by_contra! bad
    linarith only [(trapezoid_support (pos s h) h').2,
      (trapezoid_support (pos t k) k').1, gap s h t k bad]
  exact card_le_one.mpr fun s hs t ht => le_antisymm (unique t ht s hs) (unique s hs t ht)

/-- All ordered increments together. The sign can differ between
scales, but is common to the identifier at a given scale. -/
def total (S : Finset ℝ) (σ : ℝ → Bool) (x : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ s ∈ S, withSign (σ s) (shape s x * f s)

/-- Summing over at most two active scales gives 68, uniformly over
all previous choices of the regions and signs. -/
theorem total_lip (pos : ∀ s ∈ S, 0 < s)
    (gap : ∀ s ∈ S, ∀ t ∈ S, s < t → 200000000000 * s ≤ t)
    (σ : ℝ → Bool) {x y d : ℝ} (transverse : |x - y| ≤ 4 * d)
    (f g : ℝ → ℝ) (bounds : ∀ s ∈ S, 0 ≤ f s ∧ f s ≤ 1 ∧ s * |f s - g s| ≤ d) :
    |total S σ x f - total S σ y g| ≤ 68 * d := by
  let A := support S x ∪ support S y
  have sub : A ⊆ S := union_subset (filter_subset ..) (filter_subset ..)
  have small : A.card ≤ 2 :=
    (card_union_le ..).trans (Nat.add_le_add (support_card pos gap x) (support_card pos gap y))
  unfold total
  rw [← sum_sub_distrib, ← sum_subset sub (by
    intro s hs h
    have a : trapezoid (|x| / s) = 0 := by
      by_contra bad
      exact h (mem_union_left _ (mem_filter.mpr ⟨hs,bad⟩))
    have b : trapezoid (|y| / s) = 0 := by
      by_contra bad
      exact h (mem_union_right _ (mem_filter.mpr ⟨hs,bad⟩))
    simp [shape, a, b])]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _s ∈ A, 34 * d := by
      refine sum_le_sum fun s hs => ?_
      obtain ⟨lo, hi, fac⟩ := bounds s (sub hs)
      have h := one (pos s (sub hs)) transverse lo hi fac
      simpa using (withSign_sub (σ s) 0 (shape s x * f s) (shape s y * g s)).le.trans
        (by simpa using h)
    _ ≤ 68 * d := by
      rw [sum_const, nsmul_eq_mul]
      have card : (A.card : ℝ) ≤ 2 := by exact_mod_cast small
      have hd : 0 ≤ d := by linarith [abs_nonneg (x-y)]
      linarith only [mul_le_mul_of_nonneg_right card hd]

/-- The ordered field after accumulated corrections qualifies for
the same spatial estimate as a newly created field. -/
theorem field {I : Set ℝ} {p u : ℝ → ℝ} {κ : ℝ}
    (hk : 0 ≤ κ) (small : κ ≤ 1 / 1000000)
    (base : ∀ x ∈ I, ∀ y ∈ I, |p x - p y| ≤ 4 * |x - y|)
    (aux : ∀ x ∈ I, ∀ y ∈ I, |u x - u y| ≤ 68 * |x - y|) :
    Vertical I (fun t => κ * (p t + u t / 10^22)) := by
  apply Vertical.spatial _ hk small
  intro x hx y hy
  rw [add_sub_add_comm, ← sub_div]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10^22)]
  linarith only [base x hx y hy, aux x hx y hy, abs_nonneg (x - y)]

section Factor
variable {X : Type*} {d : X → X → ℝ} {s : ℝ} {E : Set X}

/-- Capping at the scale first also handles the case where the old
identifier has no exterior point. Here E is its complement. -/
def factor (d : X → X → ℝ) (E : Set X) (s : ℝ) (x : X) :=
  sInf (insert s (d x '' E)) / s

lemma factor_bounds (nonneg : ∀ x y, 0 ≤ d x y) (E : Set X) (hs : 0 < s) (x : X) :
    0 ≤ factor d E s x ∧ factor d E s x ≤ 1 ∧ ∀ y ∈ E, s * factor d E s x ≤ d x y := by
  have lo : ∀ t ∈ insert s (d x '' E), 0 ≤ t := by
    rintro t (rfl | ⟨z, _, rfl⟩)
    · exact hs.le
    · exact nonneg x z
  have hb : BddBelow (insert s (d x '' E)) := ⟨0, lo⟩
  refine ⟨div_nonneg (le_csInf (Set.insert_nonempty ..) lo) hs.le, ?_, ?_⟩
  · exact (div_le_one hs).mpr (csInf_le hb (Set.mem_insert ..))
  intro y hy
  rw [factor, mul_div_cancel₀ _ hs.ne']
  exact csInf_le hb (Set.mem_insert_of_mem _ ⟨y, hy, rfl⟩)

lemma factor_step (nonneg : ∀ x y, 0 ≤ d x y)
    (tri : ∀ x y z, d x z ≤ d x y + d y z) (E : Set X) (hs : 0 < s) (x y : X) :
    s * factor d E s x - s * factor d E s y ≤ d x y := by
  obtain ⟨_, bound, outside⟩ := factor_bounds nonneg E hs x
  rw [sub_le_comm, show s * factor d E s y = sInf (insert s (d y '' E)) by
    rw [factor, mul_div_cancel₀ _ hs.ne']]
  refine le_csInf (Set.insert_nonempty ..) ?_
  rintro t (rfl | ⟨z, hz, rfl⟩)
  · linarith only [nonneg x y, mul_le_of_le_one_right hs.le bound]
  · linarith only [outside z hz, tri x y z]

/-- The distance factor costs 1/s in Lipschitz norm throughout the
whole band, including points outside the current region. -/
theorem factor_lip (nonneg : ∀ x y, 0 ≤ d x y) (symm : ∀ x y, d x y = d y x)
    (tri : ∀ x y z, d x z ≤ d x y + d y z) (E : Set X) (hs : 0 < s) (x y : X) :
    s * |factor d E s x - factor d E s y| ≤ d x y := by
  rw [← abs_of_pos hs, ← abs_mul, mul_sub, abs_of_pos hs]
  exact abs_sub_le_iff.mpr ⟨factor_step nonneg tri E hs x y,
    (factor_step nonneg tri E hs y x).trans_eq (symm y x)⟩

end Factor

#print axioms cutoff
#print axioms size
#print axioms shape_lip
#print axioms one
#print axioms support_card
#print axioms total_lip
#print axioms field
#print axioms factor_bounds
#print axioms factor_step
#print axioms factor_lip

end GNRS.Column.Ordered
