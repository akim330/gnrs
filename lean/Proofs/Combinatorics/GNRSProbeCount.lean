import Proofs.Combinatorics.GNRSCrop
import Proofs.Combinatorics.GNRSAvailable

/-!
# Counting the retained experiments at an unselected demand

This is the shift calculation for `sub:unselected` in
`Papers/gnrs-article.tex`.
For §10 of `Research/GNRSChangingLengths.md` use the same selection
predicate, the same probability of success and the same availability
conditions as for the walk theorem. Keep the middle three quarters
of the intervals on the cumulative weight axis. After averaging over
the shift the sum of retained probabilities is at least three quarters
for each unselected demand. For each fixed shift there are at most
`6 * (H + 2)` terms, even when levels are missing.
-/

noncomputable section
open scoped Classical
namespace GNRS.Changing.Picked
open Finset Windows Windows.SelectedCenters RecordBlocks Shifts

variable {X Λ Ω Ψ ι : Type*} [MetricSpace X] [DecidableEq ι] [Fintype ι]
  {D : Setup X Λ Ω Ψ ι} (A : Picked D)

/-- The cumulative axis at one vertex uses just its row of cutoffs. -/
abbrev row (x : X) (j : ℕ) : ℝ := cutoff A.centers D.b j x

lemma row_bounds (x : X) (j : ℕ) : A.row x j ∈ Set.Icc (0 : ℝ) 1 :=
  cutoff_bounds _ _ _ _

/-- Selection is tested at the demand itself. Another demand at the same
point can select that point independently. -/
def Selected (x : X) (d : ℝ) : Prop :=
  chosen D.levels D.tests D.M D.J D.H
    (SelectedCenters.mark D.law (SelectedCenters.cutoff A.centers D.b) D.o (↑D.V) D.a D.A D.κ x d)

/-- The probabilities that occur in the original selection test. -/
def chance (D : Setup X Λ Ω Ψ ι) (x : X) (d : ℝ) (j n : ℕ) : ℝ :=
  (D.law j n).success D.o x D.V D.a D.A d D.κ (scale j)

variable (x : X) (d t : ℝ)

/-- Available levels before and after testing the shift. -/
def options : Finset ℕ := D.levels.filter (A.Available x d)
def retained : Finset ℕ := (A.options x d).filter (middle D.levels (A.row x) t)

/-- Retain the six-term band of (5), including threshold equalities. -/
def menu : Finset (ℕ × ℕ) :=
  ((A.retained x d t) ×ˢ D.tests).filter fun p => p.2 ∈ selectionBand D.tests (A.row x p.1)

theorem eligible {j n : ℕ} (h : (j,n) ∈ A.menu x d t) :
    j ∈ D.levels ∧ A.Available x d j ∧ middle D.levels (A.row x) t j ∧
      n ∈ selectionBand D.tests (A.row x j) := by
  obtain ⟨hp,hn⟩ := mem_filter.mp h
  obtain ⟨ho,hm⟩ := mem_filter.mp (mem_product.mp hp).1
  exact ⟨(mem_filter.mp ho).1,(mem_filter.mp ho).2,hm,hn⟩

lemma within : A.menu x d t ⊆ D.levels ×ˢ D.tests := by
  rintro ⟨j,n⟩ h
  obtain ⟨hj,_,_,hn⟩ := A.eligible x d t h
  exact mem_product.mpr ⟨hj,(mem_filter.mp hn).1⟩

lemma retained_card : ((A.retained x d t).card : ℝ) ≤ D.H + 2 := by
  refine available_card D.levels (A.row x) t (u := D.M * d)
    (by linarith only [D.H_ge]) (fun i _ => (A.row_bounds x i).1) _ ?_
  intro i hi
  obtain ⟨ho,hm⟩ := mem_filter.mp hi
  obtain ⟨hl,ha⟩ := mem_filter.mp ho
  exact ⟨hl,ha.1,ha.2.2,hm⟩

lemma menu_sum (f : ℕ → ℕ → ℝ) :
    ∑ p ∈ A.menu x d t, f p.1 p.2 =
      ∑ j ∈ A.retained x d t, ∑ n ∈ selectionBand D.tests (A.row x j), f j n := by
  rw [menu, sum_filter, sum_product]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter]
  congr 1
  ext n
  simp only [mem_filter, selectionBand]
  tauto

theorem menu_count : ((A.menu x d t).card : ℝ) ≤ 6 * (D.H + 2) := by
  have h := A.menu_sum x d t (fun _ _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  rw [h]
  calc
    _ ≤ ∑ _ ∈ A.retained x d t, (6 : ℝ) := by
      apply sum_le_sum
      intro j _
      exact_mod_cast selectionBand_card D.tests (A.row x j)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      linarith only [A.retained_card x d t]

/-- Average in the order shift, level and test. Only the marginals at
this center are needed, with no independence assumption on the levels. -/
theorem menu_mass {S : Finset ℝ} {w : ℝ → ℝ}
    (hm : ∀ j ∈ D.levels,
      (∑ t ∈ S with middle D.levels (A.row x) t j, w t) = 3 / 4 * A.row x j)
    (hn : ¬ A.Selected x d) :
    3 / 4 ≤ ∑ t ∈ S, w t * ∑ p ∈ A.menu x d t, chance D x d p.1 p.2 := by
  let f := fun j => ∑ n ∈ selectionBand D.tests (A.row x j), chance D x d j n
  have hs : 1 ≤ ∑ j ∈ A.options x d, A.row x j * f j := by
    unfold options Available
    unfold Selected chosen at hn
    dsimp only [SelectedCenters.mark] at hn
    apply le_of_not_gt
    intro h
    apply hn
    refine lt_of_eq_of_lt ?_ h
    apply sum_congr _ (fun _ _ => rfl)
    congr 1
  have he : ∀ t, (∑ p ∈ A.menu x d t, chance D x d p.1 p.2) =
      ∑ j ∈ A.options x d, if middle D.levels (A.row x) t j then f j else 0 := by
    intro t
    rw [A.menu_sum, retained, sum_filter]
  refine le_trans (show 3 / 4 ≤ 3 / 4 * ∑ j ∈ A.options x d, A.row x j * f j by
    linarith only [hs]) ?_
  simp only [he, mul_sum]
  rw [sum_comm (s := S)]
  refine sum_le_sum fun j hj => ?_
  simp only [mul_ite, mul_zero, ← sum_filter, ← sum_mul, hm j (mem_filter.mp hj).1]
  exact le_of_eq (by ring)

/-- One finite shift distribution works simultaneously for every
unselected demand from any prescribed finite list. -/
theorem simultaneous {α : Type*} (I : Finset α) (u : α → X) (r : α → ℝ)
    (hu : ∀ i ∈ I, ¬ A.Selected (u i) (r i)) :
    ∃ (S : Finset ℝ) (w : ℝ → ℝ), (∀ t ∈ S, 0 ≤ w t) ∧ (∑ t ∈ S, w t) = 1 ∧
      ∀ i ∈ I, 3 / 4 ≤ ∑ t ∈ S, w t *
        ∑ p ∈ A.menu (u i) (r i) t, chance D (u i) (r i) p.1 p.2 := by
  obtain ⟨S, w, hw, ht, hm⟩ := middle_law D.levels I (fun i => A.row (u i))
    (fun i _ j _ => A.row_bounds (u i) j)
  exact ⟨S, w, hw, ht, fun i hi => A.menu_mass _ _ (hm i hi) (hu i hi)⟩

#print axioms row_bounds
#print axioms eligible
#print axioms within
#print axioms retained_card
#print axioms menu_sum
#print axioms menu_count
#print axioms menu_mass
#print axioms simultaneous

end GNRS.Changing.Picked
