import Proofs.Combinatorics.GNRSProbeCount
import Proofs.Combinatorics.GNRSLocalPicked

/-!
# Padding an available demand in the translated lattice

This is the shift calculation for `sub:unselected` in
`Papers/gnrs-article.tex`.
In §10 of `Research/GNRSChangingLengths.md` the graph has been
reweighted, but selection takes place on the original geometric graph.
The estimate at the marked endpoint first controls this change of
distance. The sum of the variations of all larger-scale cutoffs is
bounded by a geometric series even for a sparse level set. A retained
hit consequently puts the entire short ball in the active region.
-/

noncomputable section
open scoped Classical
namespace GNRS.Changing.Picked
open Finset RecordBlocks Windows.SelectedCenters Shifts Trace SimpleGraph Problem

variable {X Λ Ω Ψ ι V : Type*} [MetricSpace X] [DecidableEq ι] [Fintype ι]
  {D : Setup X Λ Ω Ψ ι} (A : Picked D)

/-- Use the selection band enlarged by a factor of two in each
 direction. This closed band lies inside the open region in the
 article. The proof below shows directly that it still suffices. -/
def active (t : ℝ) (j n : ℕ) (x : X) : Prop :=
  hit D.levels (A.row x) t j ∧
    1 / 16 * decay n ≤ A.row x j ∧ A.row x j ≤ 8 * decay n

/-- The enlarged band fits in one selection band and one record band
at rescaled weights. -/
lemma active_count (t : ℝ) (j : ℕ) (x : X) :
    (D.tests.filter fun n => A.active t j n x).card ≤ 10 := by
  let w := A.row x j
  have sub : (D.tests.filter fun n => A.active t j n x) ⊆
      selectionBand D.tests (2*w) ∪ recordBand D.tests (w/4) := by
    intro n hn
    obtain ⟨hN,_,lo,hi⟩ := mem_filter.mp hn
    change _ ≤ w at lo
    change w ≤ _ at hi
    rcases le_total w (2 * decay n) with h | h
    · exact mem_union_left _ (mem_filter.mpr
        ⟨hN, by linarith only [lo], by linarith only [h]⟩)
    · exact mem_union_right _ (mem_filter.mpr
        ⟨hN, by linarith only [h, decay_pos n], by linarith only [hi]⟩)
  have hu := card_le_card sub
  exact hu.trans ((card_union_le _ _).trans
    (Nat.add_le_add (selectionBand_card ..) (recordBand_card ..)))

/-- The scaled variation over an arbitrary tail of the list. -/
lemma tail_bound (x y : X) (j : ℕ) (T : Finset ℕ) (lower : ∀ i ∈ T, j ≤ i) :
    |(∑ i ∈ T, A.row y i) - ∑ i ∈ T, A.row x i| * (D.b * scale j) ≤
      2 * dist y x := by
  have hd (i : ℕ) : |A.row y i - A.row x i| * (D.b * scale j) ≤
      dist y x * scale j * decay i := by
    rw [decay, ← div_eq_mul_inv, le_div_iff₀ (scale_pos i)]
    have hh : |A.row y i - A.row x i| * (D.b * scale i) ≤ dist y x :=
      cutoff_lip _ D.b_pos _ _ _
    linarith only [mul_le_mul_of_nonneg_right hh (scale_pos j).le]
  rw [← sum_sub_distrib]
  calc
    _ ≤ (∑ i ∈ T, |A.row y i - A.row x i|) * (D.b * scale j) :=
      mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (mul_pos D.b_pos (scale_pos j)).le
    _ ≤ dist y x * scale j * (2 * decay j) := by
      rw [sum_mul]
      refine (sum_le_sum (fun i _ => hd i)).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (dyadic_sum _ _ lower)
        (mul_nonneg dist_nonneg (scale_pos j).le)
    _ = _ := by
      unfold decay
      field_simp [(scale_pos j).ne']

variable {j n : ℕ} {x y : X} {t d : ℝ}

/-- One relative eighth suffices for both interval endpoints. -/
lemma stable_row (hj : j ∈ D.levels) (hm : middle D.levels (A.row x) t j)
    (h : 2 * dist y x ≤ A.row x j / 8 * (D.b * scale j)) :
    hit D.levels (A.row y) t j := by
  have hd := mul_pos D.b_pos (scale_pos j)
  have he (T : Finset ℕ) (hl : ∀ i ∈ T, j ≤ i) :=
    abs_le.mp (le_of_mul_le_mul_right ((A.tail_bound x y j T hl).trans h) hd)
  apply stable _ _ _ hm
  · have hu := he (D.levels.filter (j < ·)) (fun i hi => (mem_filter.mp hi).2.le)
    unfold start
    linarith only [hu.2]
  · have hu := he (D.levels.filter (j ≤ ·)) (fun i hi => (mem_filter.mp hi).2)
    rw [← finish _ _ hj, ← finish _ _ hj] at hu
    linarith only [hu.1]

/-- Both the membership bit and the choice of cutoff band are stable
throughout this ball. -/
lemma stable_active (hm : (j,n) ∈ A.menu x d t)
    (h : 2 * dist y x ≤ A.row x j / 8 * (D.b * scale j)) :
    A.active t j n y := by
  obtain ⟨hj,_,ht,hn⟩ := A.eligible _ _ _ hm
  obtain ⟨_,hl,hu⟩ := mem_filter.mp hn
  have hv : |A.row y j - A.row x j| * (D.b * scale j) ≤ dist y x :=
    cutoff_lip _ D.b_pos _ _ _
  have hle := abs_le.mp (le_of_mul_le_mul_right
    (hv.trans (show dist y x ≤ A.row x j / 8 * (D.b * scale j) by
      linarith only [h, dist_nonneg (x := y) (y := x)]))
    (mul_pos D.b_pos (scale_pos j)))
  exact ⟨A.stable_row hj ht h, by linarith only [hle.1,hl,decay_pos n],
    by linarith only [hle.2,hu,decay_pos n]⟩

/-- Room required at the coarser scale after calibration. -/
lemma room (av : A.Available x d j) (hd : 0 < d) (hJ : 100000 * D.A ≤ D.J * D.b) :
    100000 * D.A * d ≤ A.row x j * (D.b * scale j) := by
  have h : D.J * d ≤ A.row x j * scale j := av.2.1
  linarith only [mul_le_mul_of_nonneg_right hJ hd.le, mul_le_mul_of_nonneg_left h D.b_pos.le]

variable {G : SimpleGraph V} (N : Network X V G) [Fintype V] (gc : G.Connected)
  (hg : Geodesic N.Piece) {v w : V}
include gc hg

/-- Apply the marked estimate (17) before using the success predicate.
This avoids multiplying any error term by the possibly much larger
coarse radius. -/
theorem expand (hd : 0 < d) (av : A.Available (N.pt v) d j)
    (hw : distance G (A.length N j) v w ≤ D.A * d) :
    dist (N.pt w) (N.pt v) ≤ 4 * D.A * d := by
  have hm := A.marked N gc hg hd av w
  have hd' := (original N).dist_nonneg gc v w
  have hτ := mul_le_mul_of_nonneg_right A.tol hd'
  have hA := le_mul_of_one_le_left hd.le D.wide
  rw [dist_comm, ← exact_dist N hg]
  linarith only [hA, hτ, hm, hw, mul_le_mul_of_nonneg_right A.tol hd.le, hd]

/-- Stability on the whole closed ball in the new metric. -/
theorem ball_active (hJ : 100000 * D.A ≤ D.J * D.b)
    (hd : 0 < d) (hm : (j,n) ∈ A.menu (N.pt v) d t)
    (hw : distance G (A.length N j) v w ≤ D.A * d) :
    A.active t j n (N.pt w) := by
  have av := (A.eligible _ _ _ hm).2.1
  apply A.stable_active hm
  linarith only [A.expand N gc hg hd av hw, A.room av hd hJ,
    mul_nonneg (zero_le_one.trans D.wide) hd.le]

#print axioms active_count
#print axioms tail_bound
#print axioms stable_row
#print axioms stable_active
#print axioms room
#print axioms expand
#print axioms ball_active

end GNRS.Changing.Picked
