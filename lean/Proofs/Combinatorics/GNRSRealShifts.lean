import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

/-!
# The translated integer lattice in the changing-lengths proof

Equation (18) of §9 of `Research/GNRSChangingLengths.md`. At a fixed
vertex, place the intervals of lengths `ψ j` in decreasing level order.
A half-open interval is selected when a translate of ℤ meets it. Rank a
selected interval by counting lattice points between its right endpoint
and the end of the whole row. These nonnegative integer ranks are distinct
and at most one plus the total length at lower levels. This gives an
explicit bound by Mathlib's geometric series for every shift.
-/

noncomputable section
namespace GNRS.Shifts
open Finset

variable (L : Finset ℕ) (ψ : ℕ → ℝ) (θ : ℝ)

/-- Left endpoint of the interval for level `j` in decreasing order. -/
def start (j : ℕ) : ℝ := ∑ i ∈ L with j < i, ψ i

/-- Remaining length after level `j`, governing the shortening density. -/
def tail (j : ℕ) : ℝ := ∑ i ∈ L with i < j, ψ i

/-- The integer indices in the translated interval are the integers
between the two ceilings, including only the lower index. -/
def hit (j : ℕ) : Prop :=
  ⌈start L ψ j - θ⌉ < ⌈start L ψ j + ψ j - θ⌉

instance decidableHit (j : ℕ) : Decidable (hit L ψ θ j) := by
  unfold hit
  infer_instance

/-- This is precisely the half-open convention of the manuscript, even
when a translated integer lands on a common boundary. -/
theorem hit_iff (j : ℕ) : hit L ψ θ j ↔
    ∃ k : ℤ, θ + k ∈ Set.Ico (start L ψ j) (start L ψ j + ψ j) := by
  constructor
  · intro h
    have h' := Int.lt_ceil.mp h
    refine ⟨⌈start L ψ j - θ⌉, ?_, ?_⟩
    · linarith only [Int.le_ceil (start L ψ j - θ)]
    · linarith only [h']
  · rintro ⟨k, hlo, hhi⟩
    exact lt_of_le_of_lt (Int.ceil_le.mpr (show start L ψ j - θ ≤ k by linarith only [hlo]))
      (Int.lt_ceil.mpr (by linarith only [hhi]))

/-- End of the current interval, expressed as one filtered sum. -/
lemma finish {j : ℕ} (hj : j ∈ L) :
    start L ψ j + ψ j = ∑ i ∈ L with j ≤ i, ψ i := by
  have h : L.filter (j ≤ ·) = insert j (L.filter (j < ·)) := by
    ext i
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨hi, hji⟩
      rcases hji.eq_or_lt with h | h
      · exact .inl h.symm
      · exact .inr ⟨hi,h⟩
    · rintro (rfl | ⟨hi,h⟩)
      · exact ⟨hj,le_rfl⟩
      · exact ⟨hi,h.le⟩
  rw [h, sum_insert (by simp), add_comm]
  rfl

lemma total {j : ℕ} (hj : j ∈ L) :
    start L ψ j + ψ j + tail L ψ j = ∑ i ∈ L, ψ i := by
  rw [finish L ψ hj, tail]
  simpa only [not_le] using sum_filter_add_sum_filter_not L (j ≤ ·) ψ

/-- Nonnegative weights make the intervals disjoint in decreasing order. -/
lemma ordered (hψ : ∀ j ∈ L, 0 ≤ ψ j) {i j : ℕ} (hj : j ∈ L) (hij : i < j) :
    start L ψ j + ψ j ≤ start L ψ i := by
  rw [finish L ψ hj, start]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun k hk _ => hψ k (mem_filter.mp hk).1)
  intro k hk
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨h₁, hij.trans_le h₂⟩

/-- Number of translated integers to the right of the current interval
and strictly before the end of the whole row. -/
def rank (j : ℕ) : ℕ :=
  (⌈(∑ i ∈ L, ψ i) - θ⌉ - ⌈start L ψ j + ψ j - θ⌉).toNat

lemma cast_rank (hψ : ∀ j ∈ L, 0 ≤ ψ j) {j : ℕ} (hj : j ∈ L) :
    (rank L ψ θ j : ℤ) =
      ⌈(∑ i ∈ L, ψ i) - θ⌉ - ⌈start L ψ j + ψ j - θ⌉ := by
  have ht : 0 ≤ tail L ψ j := sum_nonneg fun i hi => hψ i (mem_filter.mp hi).1
  have he : start L ψ j + ψ j ≤ ∑ i ∈ L, ψ i :=
    (le_add_of_nonneg_right ht).trans_eq (total L ψ hj)
  exact Int.toNat_of_nonneg (sub_nonneg.mpr (Int.ceil_mono (sub_le_sub_right he θ)))

/-- The rank cannot exceed the remaining arclength by more than one. -/
lemma rank_le (hψ : ∀ j ∈ L, 0 ≤ ψ j) {j : ℕ} (hj : j ∈ L) :
    (rank L ψ θ j : ℝ) ≤ tail L ψ j + 1 := by
  have h := congrArg (fun z : ℤ => (z : ℝ)) (cast_rank L ψ θ hψ hj)
  simp only [Int.cast_natCast, Int.cast_sub] at h
  linarith only [h, total L ψ hj, Int.ceil_lt_add_one ((∑ i ∈ L, ψ i) - θ),
    Int.le_ceil (start L ψ j + ψ j - θ)]

lemma rank_lt (hψ : ∀ j ∈ L, 0 ≤ ψ j) {i j : ℕ} (hi : i ∈ L) (hj : j ∈ L)
    (hij : i < j) (h : hit L ψ θ i) : rank L ψ θ i < rank L ψ θ j := by
  have he := Int.ceil_mono (sub_le_sub_right (ordered L ψ hψ hj hij) θ)
  have hd := sub_lt_sub_left (he.trans_lt h) ⌈(∑ i ∈ L, ψ i) - θ⌉
  rw [← cast_rank L ψ θ hψ hi, ← cast_rank L ψ θ hψ hj] at hd
  exact_mod_cast hd

/-- An explicit geometric-series constant, independent of the mesh,
the number of levels and the shift. -/
def bound (r : ℝ) := Real.exp r * (1 - Real.exp (-r))⁻¹

/-- Equation (18) in one row. No upper bound on the interval lengths
is needed for this pointwise estimate. -/
theorem vertex_sum (hψ : ∀ j ∈ L, 0 ≤ ψ j) {r : ℝ} (hr : 0 < r) :
    ∑ j ∈ L with hit L ψ θ j, Real.exp (-r * tail L ψ j) ≤ bound r := by
  let S := L.filter (hit L ψ θ)
  have hinj : Set.InjOn (rank L ψ θ) S := by
    intro i hi j hj he
    obtain ⟨hi, h₁⟩ := mem_filter.mp hi
    obtain ⟨hj, h₂⟩ := mem_filter.mp hj
    rcases lt_trichotomy i j with h | h | h
    · exact ((rank_lt L ψ θ hψ hi hj h h₁).ne he).elim
    · exact h
    · exact ((rank_lt L ψ θ hψ hj hi h h₂).ne he.symm).elim
  have hn := (Real.exp_pos (-r)).le
  have hs : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hr)
  calc
    _ ≤ ∑ j ∈ S, Real.exp r * Real.exp (-r) ^ rank L ψ θ j := by
      apply sum_le_sum
      intro j hj
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left (rank_le L ψ θ hψ (mem_filter.mp hj).1) hr.le]
    _ = Real.exp r * ∑ n ∈ S.image (rank L ψ θ), Real.exp (-r) ^ n := by
      rw [sum_image hinj, mul_sum]
    _ ≤ bound r := by
      unfold bound
      rw [← tsum_geometric_of_lt_one hn hs]
      exact mul_le_mul_of_nonneg_left
        ((summable_geometric_of_lt_one hn hs).sum_le_tsum _ (fun _ _ => pow_nonneg hn _))
        (Real.exp_pos _).le

#print axioms hit_iff
#print axioms finish
#print axioms total
#print axioms ordered
#print axioms cast_rank
#print axioms rank_le
#print axioms rank_lt
#print axioms vertex_sum

end GNRS.Shifts
