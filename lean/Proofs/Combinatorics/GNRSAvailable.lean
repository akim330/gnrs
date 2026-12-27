import Proofs.Combinatorics.GNRSRealEdgeSum
import Proofs.Combinatorics.GNRSBridge

/-!
# Availability for the actual shortened lengths

Keep the cutoff rate and the selected centers fixed while varying the
level. A mark in the strict intermediate sum in (4) is a mark for the
real scale list in the walk induction. No consecutiveness of the list
of available levels is needed.
-/

noncomputable section
namespace GNRS.Changing
open RecordBlocks Windows.SelectedCenters Trace Finset

variable {X Λ Ω Ψ ι : Type*} [MetricSpace X] {D : Setup X Λ Ω Ψ ι}

/-- Quantitative choices for the shortening argument, made independently
of which admissible sets of centers the selection procedure produces. -/
structure Rates (D : Setup X Λ Ω Ψ ι) where
  τ : ℝ
  cap : ℝ
  m : ℕ
  positive : 0 < τ
  tol : τ ≤ 1 / 1000
  rate : 0 < cap
  slow : 768 * cap ≤ τ * D.b
  absorb : 2 * D.C₄ ≤ D.H
  small : 2 * cap * D.C₄ ≤ τ
  band : D.M < 2 ^ m
  last : cap * (D.H + m) ≤ 1 / 4

variable [DecidableEq ι] [Fintype ι]

/-- Store all levels in the selection. Only the levels strictly before
a given level in increasing order enter its shortened lengths. -/
structure Picked (D : Setup X Λ Ω Ψ ι) extends Rates D where
  demands : ℕ → Set (X × ℝ)
  centers : ℕ → Set X
  sized : D.Sized demands
  selected : D.Selects centers demands

namespace Picked

variable (A : Picked D)

/-- Actual existence, using the descending choice of centers. -/
theorem choose_centers (B : Rates D) (I : ℕ → Set (X × ℝ)) (hI : D.Sized I) :
    ∃ A : Picked D, A.toRates = B ∧ A.demands = I := by
  obtain ⟨C, hC⟩ := D.select hI
  exact ⟨⟨B, I, C, hI, hC⟩, rfl, rfl⟩

/-- The three tests in (4), excluding membership in the level list. -/
def Available (x : X) (d : ℝ) (j : ℕ) : Prop :=
  D.M * d < scale j ∧ D.J * d ≤ cutoff A.centers D.b j x * scale j ∧
    (∑ i ∈ D.levels with D.M * d < scale i ∧ i < j, cutoff A.centers D.b i x) ≤ D.H

/-- The actual shortening density from the edge budget (19). -/
abbrev density (j : ℕ) : C(X, ℝ) :=
  Shifts.density D.levels A.centers D.b A.cap j

/-- Use precisely the shorter part of the selected list. -/
def scales (j : ℕ) : Scales X :=
  cutoffScales (D.levels.filter (· < j)) A.centers D.b A.τ A.cap A.cap D.b_pos
    A.positive.le A.tol A.slow A.rate.le le_rfl

lemma profile (j : ℕ) (i : ℕ) (hi : i ∈ D.levels.filter (· < j)) (x : X) :
    (A.scales j).ψ (scale i) x = cutoff A.centers D.b i x :=
  cutoffScales_profile _ _ _ _ _ _ _ _ _ _ _ _ _ hi x

lemma weight_eq (j : ℕ) : (A.scales j).weight = A.density j := by
  have he := Network.density_eq D.b (S := A.scales j) rfl (A.profile j)
  refine Eq.trans ?_ he
  ext x
  change Real.exp 0 * (A.scales j).density (A.scales j).radii x = _
  rw [Real.exp_zero, one_mul]

lemma radii_bound (j : ℕ) : ∀ r ∈ (A.scales j).radii, r ≤ scale j := by
  intro r hr
  obtain ⟨i, hi, rfl⟩ := mem_image.mp
    (show r ∈ (D.levels.filter (· < j)).image scale from hr)
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (mem_filter.mp hi).2.le

omit [DecidableEq ι] [Fintype ι] in
lemma consecutive (D : Setup X Λ Ω Ψ ι) (j : ℕ) :
    Consecutive D.levels (D.levels.filter (· < j)) where
  subset := filter_subset _ _
  between _ hr hi _ h := mem_filter.mpr ⟨hi, h.trans_lt (mem_filter.mp hr).2⟩

/-- The strict cumulative sum is unchanged on passing from the
indices to real radii. In particular the cutoff level is excluded. -/
theorem mark {j : ℕ} {x : X} {d : ℝ} (hd : 0 < d) (av : A.Available x d j) :
    (A.scales j).Mark x d D.M D.H A.m := by
  have h : (A.scales j).radii = (D.levels.filter (· < j)).image scale := rfl
  refine ⟨hd, ?_, A.band, ?_, A.last⟩
  · intro r hr
    rw [h] at hr
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hr
    rw [A.profile j i hi]
    exact (cutoff_bounds ..).2
  · have mono : StrictMono scale := pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)
    rw [Scales.mass, ContinuousMap.sum_apply, h, filter_image,
      sum_image mono.injective.injOn]
    refine le_trans (le_of_eq ?_) av.2.2
    refine sum_congr ?_ ?_
    · ext i
      simp only [mem_filter, and_assoc, and_left_comm, and_comm]
    · intro i hi
      exact A.profile j i (mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.2⟩) x

/-- The selection and record arguments apply to both nonnegative
objectives on this network. -/
theorem record {V : Type*} {G : SimpleGraph V} (N : Network X V G)
    (hg : Geodesic N.Piece) (dir : Bool) (j : ℕ) :
    (N.measured hg dir).RecordEstimate (A.scales j) D.C₄ D.H :=
  D.record_estimate (N.measured hg dir) (N.measured_param hg dir)
    A.sized A.selected (consecutive D j) rfl (A.profile j)

end Picked

#print axioms Picked.choose_centers
#print axioms Picked.profile
#print axioms Picked.weight_eq
#print axioms Picked.radii_bound
#print axioms Picked.consecutive
#print axioms Picked.mark
#print axioms Picked.record

end GNRS.Changing
