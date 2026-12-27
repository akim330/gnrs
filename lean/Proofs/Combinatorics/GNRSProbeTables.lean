import Proofs.Combinatorics.GNRSJoint
import Proofs.Combinatorics.GNRSArclength
import Proofs.Combinatorics.GNRSChoosing

/-!
# Record tables from a finite mesh and padded partitions

We construct the input of the signed-walk induction for the clipped
distance profiles in §§3–6 of `Research/GNRSChangingLengths.md`.
The partition distributions and the mesh are fixed simultaneously for
all walks. Neither the choice of sign nor the favorable orientation of
an individual window changes the law used for demand selection.
-/

noncomputable section
namespace GNRS.Changing

open Finset RecordBlocks Windows Windows.SelectedCenters ProbeLaw

/-- Ratio of test length to the product of the two dyadic scales. -/
def width (K : ℕ) : ℝ := 32 * decay K

lemma width_pos (K : ℕ) : 0 < width K := mul_pos (by norm_num) (decay_pos K)

/-- The last radius of the chord tests is exactly the length of the
probe at the same two indices. -/
theorem radius_eq (K j n : ℕ) :
    Table.radius K j n = width K * decay n * scale j := by
  unfold Table.radius width decay scale
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    zpow_natCast, zpow_natCast, pow_add, div_eq_mul_inv, mul_inv]
  norm_num
  ring

/-- Fixed choices, including the two partition distributions. Arbitrary
extra indices can be given laws without requiring any mesh estimate.
The sign and the fine bits will be drawn by `experiment`. -/
structure Setup (X Λ Ω Ψ ι : Type*) [MetricSpace X] where
  levels : Finset ℕ
  tests : Finset ℕ
  retained : ∀ j ∈ levels, ∀ n ≤ j, n ∈ tests
  V : Finset X
  o : X
  h : X → ℝ
  lip : LipschitzWith 1 h
  K : ℕ
  a : ℝ
  γ : ℝ
  ε : ℝ
  C₀ : ℝ
  π : ℝ
  b : ℝ
  A : ℝ
  κ : ℝ
  J : ℝ
  M : ℝ
  H : ℝ
  tilt : 0 < a
  tilt_le : a ≤ 1 / 100
  tilt_small : 1000 * a * C₀ ≤ ε
  tol : 0 < γ
  tol_small : 40 * γ ≤ a
  eps : 0 < ε
  eps_le : ε ≤ 1 / 8
  diam : 1 ≤ C₀
  pad : 0 < π
  b_pos : 0 < b
  transfer : 4 * b ≤ κ
  slack : κ ≤ 1
  wide : 1 ≤ A
  fit : C₀ * width K ≤ b / 20
  J_ge : 1 ≤ J
  M_ge : 1 ≤ M
  H_ge : 100 ≤ H
  payment : 100 * A ≤ J * width K
  coarse : ∀ j n, PartitionLaw X Λ Ω V (C₀ * Table.radius K j n) (8 * Table.radius K j n) π
  fine : ∀ j n, PartitionLaw X ι Ψ V (Table.radius K j n / 8) (ε * Table.radius K j n) π
  mesh : ∀ j ∈ levels, ∀ n ∈ tests, ∀ x : X, ∃ w ∈ V,
    dist x w ≤ ε * Table.radius K j n / 10000

namespace Setup

variable {X Λ Ω Ψ ι : Type*} [MetricSpace X] (D : Setup X Λ Ω Ψ ι)

/-- Guaranteed mass of a successful subfamily for either prescribed sign. -/
def q : ℝ := D.π * D.π / 2 * (1 / (2 : ℝ) ^ (⌈64 * D.C₀ / D.ε⌉₊ + 2))

lemma q_pos : 0 < D.q := by
  have := D.pad
  unfold q
  positivity

/-- The exact scale bound for the shorter interval. -/
lemma small (j n : ℕ) :
    Table.radius D.K j n ≤ D.b / 20 * decay n * scale j := by
  rw [radius_eq]
  have h := (le_mul_of_one_le_left (width_pos D.K).le D.diam).trans D.fit
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (decay_pos n).le)
    (scale_pos j).le

lemma fits (j n : ℕ) : D.C₀ * Table.radius D.K j n ≤ scale j := by
  have hd : decay n ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hb : D.C₀ * width D.K ≤ 1 := by linarith only [D.fit, D.transfer, D.slack]
  rw [radius_eq, ← mul_assoc, ← mul_assoc]
  exact mul_le_of_le_one_left (scale_pos j).le
    ((mul_le_of_le_one_left (decay_pos n).le hb).trans hd)

lemma parameters (j n : ℕ) :
    ProbeRise.Parameters D.a D.γ D.ε D.C₀ (Table.radius D.K j n) (scale j) :=
  ⟨(Table.radius_pos _ _ _).le,
    (le_mul_of_one_le_left (Table.radius_pos _ _ _).le D.diam).trans (D.fits j n),
    D.diam, D.eps.le, D.eps_le.trans (by norm_num), D.tilt.le, D.tilt_le,
    D.tilt_small, D.tol_small⟩

variable [DecidableEq ι] [Fintype ι]

/-- The common finite law used both in (5) and (6). -/
def law (j n : ℕ) : Experiment X (Sample Ω Ψ ι) :=
  experiment (D.coarse j n) (D.fine j n) D.h D.lip

variable (centers : ℕ → Set X) {Q : ℝ → X} {L : ℝ}

/-- Extend the weights by zero. The probabilities count the union over
all coarse parts of the sampled partition. Only the original finite mesh
enters the test for each part. -/
def table (hQ : LipschitzWith 1 Q) (hL : 0 ≤ L) : Table where
  L := L
  length_nonneg := hL
  levels := D.levels
  tests := D.tests
  retained := D.retained
  M := D.M
  J := D.J
  H := D.H
  M_ge := D.M_ge
  J_ge := D.J_ge
  H_ge := D.H_ge
  w j := (Set.Icc 0 L).indicator (cutoff centers D.b j ∘ Q)
  p j n := (D.law j n).record Q D.o (↑D.V) D.a (scale j) (Table.radius D.K j n) L
  w_meas j _ := ((continuous_cutoff centers D.b j).comp hQ.continuous).measurable.indicator
    measurableSet_Icc
  p_meas j _ n _ := (D.law j n).measurable_record D.V.finite_toSet
    (experiment_parts_finite (D.coarse j n) (D.fine j n) D.h D.lip) hQ.continuous
  weight := by
    intro j _ t
    by_cases ht : t ∈ Set.Icc 0 L
    · rw [Set.indicator_of_mem ht]
      exact cutoff_bounds centers D.b j (Q t)
    · rw [Set.indicator_of_notMem ht]
      exact ⟨le_rfl, zero_le_one⟩
  zero _ _ _ ht := Set.indicator_of_notMem ht _
  prob j _ n _ t := (D.law j n).record_bounds
    (experiment_total (D.coarse j n) (D.fine j n) D.h D.lip) t

variable (hQ : LipschitzWith 1 Q) (hL : 0 ≤ L)

lemma table_weight (j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    (D.table centers hQ hL).w j x = cutoff centers D.b j (Q x) :=
  Set.indicator_of_mem hx _

/-- At most five percent of the upper end of a weight bin can be lost
while moving from a center to any of its record positions. -/
lemma variation (j n : ℕ) {t x : ℝ} (hl : 32 * scale j ≤ t)
    (hr : t + 32 * scale j ≤ L)
    (hx : x ∈ Set.Icc (t - Table.radius D.K j n) (t + Table.radius D.K j n)) :
    |(D.table centers hQ hL).w j x - (D.table centers hQ hL).w j t| ≤ decay n / 20 := by
  have hs := scale_pos j
  have short := (D.parameters j n).short_le
  have tx : x ∈ Set.Icc 0 L :=
    ⟨by linarith only [hs, short, hx.1, hl], by linarith only [hs, short, hx.2, hr]⟩
  have tt : t ∈ Set.Icc 0 L := ⟨by linarith only [hs, hl], by linarith only [hr, hs]⟩
  rw [D.table_weight centers hQ hL j tx, D.table_weight centers hQ hL j tt]
  apply le_of_mul_le_mul_right _ (mul_pos D.b_pos hs)
  have hdist : dist x t ≤ Table.radius D.K j n := by
    rw [Real.dist_eq]
    exact abs_le.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
  refine (cutoff_lip centers D.b_pos j _ _).trans ?_
  have lip := hQ.dist_le_mul x t
  rw [NNReal.coe_one, one_mul] at lip
  exact (lip.trans hdist).trans ((D.small j n).trans_eq (by ring))

/-- The same random law controls every eligible window of this walk.
The sign is included in the probability lower bound. -/
theorem experiments {B : Finset ℕ} (piece : Consecutive D.levels B) :
    (D.table centers hQ hL).Experiments (Sample Ω Ψ ι) B Q D.o (↑D.V) D.h
      D.K D.a D.γ D.ε D.C₀ D.q := by
  refine ⟨fun j _ n _ => D.parameters j n, ?_, ?_⟩
  · intro j _ n _ t hl hr x hx
    exact D.variation centers hQ hL j n hl hr hx
  · intro j hj n hn e hw H hH
    have fit : 4 * D.C₀ * Table.radius D.K j n ≤ 32 * scale j := by
      linarith only [D.fits j n, scale_pos j]
    exact joint_batch (D.coarse j n) (D.fine j n) D.h D.lip (o := D.o)
      (L := L) (a := D.a) hw D.pad D.eps D.eps_le (Table.radius_pos _ _ _)
      (scale_pos j).le fit (fun s _ => D.mesh j (piece.subset hj) n hn _) hH

/-- Equations (4)–(5) for the selected centers. A point can be the
center of several demands. Any one successful selection suffices to
put the point into the cutoff at that level. -/
def Selects (demands : ℕ → Set (X × ℝ)) : Prop :=
  ∀ r ∈ D.levels, ∀ x, x ∈ centers r ↔
    ∃ d, (x, d) ∈ demands r ∧ chosen D.levels D.tests D.M D.J D.H
      (mark D.law (cutoff centers D.b) D.o (↑D.V) D.a D.A D.κ x d)

/-- Demands have their assigned dyadic size and start on the test mesh. -/
def Sized (demands : ℕ → Set (X × ℝ)) : Prop :=
  ∀ r ∈ D.levels, ∀ x d, (x, d) ∈ demands r →
    x ∈ D.V ∧ scale r ≤ d ∧ d < 2 * scale r

variable {demands : ℕ → Set (X × ℝ)}

theorem select (hs : D.Sized demands) : ∃ C, D.Selects C demands :=
  exists_centers D.levels D.tests D.M D.J D.H D.law D.o (↑D.V) D.a D.A D.b D.κ
    demands D.M_ge (fun j hj x d hd => (hs j hj x d hd).2.1)

/-- Use the same experiment in the table and at the selected centers.
This is the only place where the mesh vertices of the demands are needed. -/
theorem marks (hseg : WitnessTransfer.HasSegments X)
    (hs : D.Sized demands) (hsel : D.Selects centers demands) :
    (D.table centers hQ hL).HasMarks := by
  refine hasMarks_of_cutoff (E := D.law) (V := ↑D.V) (o := D.o) (centers := centers)
    hseg hQ.lipschitzOnWith (D.tilt_le.trans (by norm_num)) D.wide D.slack
    (width_pos D.K).le D.b_pos D.transfer D.payment
    (fun j _ _ ht => D.table_weight centers hQ hL j ht) ?_ ?_
  · intro j _ n _ t _
    rw [← radius_eq]
    rfl
  · intro r hr x hx
    obtain ⟨d, hd, hsel'⟩ := (hsel r hr x).mp hx
    obtain ⟨hv, hlo, hhi⟩ := hs r hr x d hd
    exact ⟨hv, d, hlo, hhi, hsel'⟩

#print axioms radius_eq
#print axioms q_pos
#print axioms small
#print axioms fits
#print axioms parameters
#print axioms table
#print axioms table_weight
#print axioms variation
#print axioms experiments
#print axioms select
#print axioms marks

end Setup
end GNRS.Changing
