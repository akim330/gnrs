import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith

/-!
# Distance weights for disjoint families of cells

For §§9–11 of `Research/GNRSChangingLengths.md`, the value in a cell
is the distance to its complement capped by a prescribed size. We allow
empty cells and a cell equal to the entire space. In the latter case
we use the cap throughout, since Mathlib's infimum distance to an empty
set is zero. No covering hypothesis is needed.
-/

noncomputable section
open scoped Classical
namespace GNRS.Cells
open Metric

variable {X ι : Type*} [MetricSpace X]

/-- A disjoint family of sets with a separate cap at each index. -/
structure Family (X ι : Type*) where
  cell : ι → Set X
  size : ι → ℝ
  unq : ∀ i j x, x ∈ cell i → x ∈ cell j → i = j
  pos : ∀ i, 0 < size i

namespace Family
variable (P : Family X ι) {x y : X} {i : ι} {r : ℝ}

/-- Capped distance in one cell. -/
def depth (i : ι) (x : X) : ℝ :=
  if ((P.cell i)ᶜ).Nonempty then min (P.size i) (infDist x (P.cell i)ᶜ) else P.size i

/-- Use zero at uncovered vertices. -/
def weight (x : X) : ℝ :=
  if h : ∃ j, x ∈ P.cell j then P.depth h.choose x else 0

lemma inside (hx : x ∈ P.cell i) : P.weight x = P.depth i x := by
  have h : ∃ j, x ∈ P.cell j := ⟨i, hx⟩
  rw [weight, dite_eq_left h, P.unq _ _ _ h.choose_spec hx]

lemma outside (hx : ∀ i, x ∉ P.cell i) : P.weight x = 0 := by
  exact dite_eq_right (not_exists.mpr hx)

lemma nonneg (x : X) : 0 ≤ P.weight x := by
  unfold weight
  split
  · unfold depth
    split
    · exact le_min (P.pos _).le infDist_nonneg
    · exact (P.pos _).le
  · exact le_rfl

lemma le_size (hx : x ∈ P.cell i) : P.weight x ≤ P.size i := by
  rw [P.inside hx, depth]
  split
  · exact min_le_left _ _
  · exact le_rfl

lemma across (hx : x ∈ P.cell i) (hy : y ∉ P.cell i) : P.weight x ≤ dist x y := by
  rw [P.inside hx, depth, ite_eq_left (show ((P.cell i)ᶜ).Nonempty from ⟨y, hy⟩)]
  exact (min_le_right _ _).trans (infDist_le_dist_of_mem (show y ∈ (P.cell i)ᶜ from hy))

/-- A padded vertex has at least the padding radius as its weight,
provided the cap is large enough. -/
lemma padded (hx : x ∈ P.cell i) (hr : r ≤ P.size i)
    (h : ∀ z, dist x z < r → z ∈ P.cell i) : r ≤ P.weight x := by
  rw [P.inside hx, depth]
  split
  · rename_i ne
    exact le_min hr ((le_infDist ne).mpr fun z hz => le_of_not_gt fun he => hz (h _ he))
  · exact hr

lemma step (x y : X) : P.weight x ≤ P.weight y + dist x y := by
  by_cases h : ∃ i, x ∈ P.cell i
  · obtain ⟨i, hx⟩ := h
    by_cases hy : y ∈ P.cell i
    · rw [P.inside hx, P.inside hy, depth, depth]
      split
      · rw [← min_add_add_right]
        exact le_min ((min_le_left _ _).trans (le_add_of_nonneg_right dist_nonneg))
          ((min_le_right _ _).trans infDist_le_infDist_add_dist)
      · exact le_add_of_nonneg_right dist_nonneg
    · exact (P.across hx hy).trans (le_add_of_nonneg_left (P.nonneg _))
  · rw [P.outside (not_exists.mp h)]
    exact add_nonneg (P.nonneg _) dist_nonneg

theorem lip (x y : X) : |P.weight x - P.weight y| ≤ dist x y := by
  have h := P.step y x
  rw [dist_comm] at h
  exact abs_le.mpr ⟨by linarith only [h], by linarith only [P.step x y]⟩

omit [MetricSpace X] in
lemma disj (i j : ι) (ne : i ≠ j) : Disjoint (P.cell i) (P.cell j) :=
  Set.disjoint_left.mpr fun x hx hy => ne (P.unq i j x hx hy)

/-- A ball of radius below the weight stays in the same cell.
This form also covers initially unknown membership. -/
lemma inner (hx : 0 < P.weight x) :
    ∃ i, x ∈ P.cell i ∧ ∀ y, dist x y < P.weight x → y ∈ P.cell i := by
  by_cases h : ∃ i, x ∈ P.cell i
  · obtain ⟨i, hi⟩ := h
    exact ⟨i, hi, fun _ hy => Classical.byContradiction fun h => hy.not_ge (P.across hi h)⟩
  · exact (hx.ne' (P.outside (not_exists.mp h))).elim

#print axioms inside
#print axioms outside
#print axioms nonneg
#print axioms le_size
#print axioms across
#print axioms padded
#print axioms step
#print axioms lip
#print axioms disj
#print axioms inner

end Family
end GNRS.Cells
