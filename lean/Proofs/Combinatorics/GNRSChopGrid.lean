import Proofs.Combinatorics.GNRSChopDiameter
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Two offsets for each distance chop

At least one of two grids of width `r` displaced by half a period
puts a given point far enough inside its band that every trip of
length at most `r/8` stays in its current component. We choose shifts
for the proof of the padding probability only. The eventual partition
law will sample all strings of shifts with equal weight.
-/

noncomputable section
namespace GNRS.Chop

variable {r a x y : ℝ}

def offset (r : ℝ) (i : Bool) : ℝ := if i then r / 2 else 0

/-- Lower endpoint of the half-open band containing `x`. -/
def grid (r : ℝ) (i : Bool) (x : ℝ) : ℝ :=
  (⌊(x - offset r i) / r⌋ : ℝ) * r + offset r i

lemma grid_eq (hr : 0 < r) (i : Bool) (m : ℤ)
    (lo : (m : ℝ) * r + offset r i ≤ x)
    (hi : x < (m : ℝ) * r + offset r i + r) :
    grid r i x = (m : ℝ) * r + offset r i := by
  have eq : ⌊(x - offset r i) / r⌋ = m := by
    rw [Int.floor_eq_iff, le_div_iff₀ hr, div_lt_iff₀ hr]
    constructor <;> linarith only [lo, hi]
  rw [grid, eq]

lemma grid_bounds (hr : 0 < r) (i : Bool) (x : ℝ) :
    grid r i x ≤ x ∧ x < grid r i x + r := by
  have hl := (le_div_iff₀ hr).mp (Int.floor_le ((x - offset r i) / r))
  have hu := (div_lt_iff₀ hr).mp (Int.lt_floor_add_one ((x - offset r i) / r))
  unfold grid
  constructor <;> linarith only [hl, hu]

lemma grid_same (hr : 0 < r) (i : Bool) (hl : grid r i x ≤ y)
    (hu : y < grid r i x + r) : grid r i x = grid r i y :=
  (grid_eq hr i ⌊(x - offset r i) / r⌋ hl hu).symm

lemma grid_choice (hr : 0 < r) (x : ℝ) : ∃ i : Bool,
    grid r i x ≤ x - r / 8 ∧ x + r / 8 < grid r i x + r := by
  let m := ⌊x / r⌋
  obtain ⟨hl, hu⟩ := grid_bounds hr false x
  have eq : grid r false x = (m : ℝ) * r := by simp [grid, offset, m]
  rw [eq] at hl hu
  have aux (n : ℤ) (lo : (n : ℝ) * r + r / 2 ≤ x - r / 8)
      (hi : x + r / 8 < (n : ℝ) * r + r / 2 + r) :
      grid r true x ≤ x - r / 8 ∧ x + r / 8 < grid r true x + r := by
    rw [grid_eq hr true n]
    · exact ⟨lo, hi⟩
    · change (n : ℝ) * r + r / 2 ≤ _
      linarith only [hr, lo]
    · change _ < (n : ℝ) * r + r / 2 + r
      linarith only [hr, hi]
  by_cases lo : (m : ℝ) * r ≤ x - r / 8
  · by_cases hi : x + r / 8 < (m : ℝ) * r + r
    · exact ⟨false, by rw [eq]; exact ⟨lo, hi⟩⟩
    · exact ⟨true, aux m (by linarith) (by linarith)⟩
  · refine ⟨true, aux (m-1) ?_ ?_⟩ <;> push_cast <;> linarith

namespace Radial

open SimpleGraph
variable {V : Type*} [MetricSpace V] {G : SimpleGraph V} {U : Set V}
  (D : Radial G U) {v w : V}

/-- A single cut into components of half-open bands. -/
def piece (r : ℝ) (i : Bool) (v : V) : Set V :=
  cell G (D.band (grid r i (D.f v)) r) v

lemma band_mem (hr : 0 < r) (i : Bool) (hv : v ∈ U) :
    v ∈ D.band (grid r i (D.f v)) r := ⟨hv, grid_bounds hr _ _⟩

lemma piece_mem (hr : 0 < r) (i : Bool) (hv : v ∈ U) : v ∈ D.piece r i v :=
  mem_cell _ (D.band_mem hr i hv)

lemma piece_conn (hr : 0 < r) (i : Bool) (hv : v ∈ U) :
    (G.induce (D.piece r i v)).Connected :=
  cell_connected _ (D.band_mem hr i hv)

lemma piece_sub (r : ℝ) (i : Bool) (v : V) : D.piece r i v ⊆ U :=
  fun _ h => (cell_sub _ _ _ h).1

lemma piece_eq (hr : 0 < r) (i : Bool) (hw : w ∈ D.piece r i v) :
    D.piece r i v = D.piece r i w := by
  have h := cell_sub _ _ _ hw
  unfold piece
  rw [cell_eq hw, grid_same hr i h.2.1 h.2.2]

/-- For the favorable offset the same walk is still present in the piece.
This lets the next round use the new intrinsic distance. -/
lemma piece_pad (hr : 0 < r) (v : V) :
    ∃ i, ∀ w l, Trip G U v w l → l ≤ r / 8 → Trip G (D.piece r i v) v w l := by
  obtain ⟨i, lo, hi⟩ := grid_choice hr (D.f v)
  refine ⟨i, ?_⟩
  intro w l p hl
  apply Trip.in_cell
  refine p.restrict ?_
  intro z b q hb
  exact ⟨q.dst, by linarith only [lo, D.lower q, hb, hl],
    by linarith only [hi, D.upper q, hb, hl]⟩

end Radial

#print axioms grid_eq
#print axioms grid_bounds
#print axioms grid_same
#print axioms grid_choice
#print axioms Radial.band_mem
#print axioms Radial.piece_mem
#print axioms Radial.piece_conn
#print axioms Radial.piece_sub
#print axioms Radial.piece_eq
#print axioms Radial.piece_pad

end GNRS.Chop
