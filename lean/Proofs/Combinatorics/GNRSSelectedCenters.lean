import Proofs.Combinatorics.GNRSWalkEstimate
import Proofs.Combinatorics.GNRSWitnessTransfer
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Selected centers supply marks for the GNRS walk estimate

We supply the geometric inputs to the counting argument of §4 of
`Research/GNRSChangingLengths.md`. At each pair of indices we use a single
finite experiment for both record and success probabilities. A positive
cutoff identifies a nearby selected center. Its selection sum is computed
from the original success events, with no reference to the walk.

The argument applies to pseudometric spaces admitting shortest segments.
It does not require independence of any of the tests. The existence of
a probe law giving enough records on good windows is a separate issue.
-/

noncomputable section
namespace GNRS.Windows.SelectedCenters

open Finset RecordBlocks WitnessTransfer

variable {X Ω : Type*} [PseudoMetricSpace X]
  {Q : ℝ → X} {o : X} {V : Set X} {a A b κ W L R ℓ : ℝ}

/-- One finite test. The ambient outcome type may be shared across tests
even when the supports differ. The only condition on the parts needed for
transfer is that the two events use the same family and the same probes. -/
structure Experiment (X Ω : Type*) [PseudoMetricSpace X] where
  /-- The support of the joint experiment. -/
  outcomes : Finset Ω
  /-- Weight of each outcome on the support. -/
  mass : Ω → ℝ
  /-- The coarse parts in the sampled partition. -/
  parts : Ω → Set (Set X)
  /-- The function u of §2, evaluated on the whole space for each part. -/
  probe : Ω → Set X → X → ℝ
  /-- Zero mass outcomes are allowed. -/
  nonneg : ∀ i ∈ outcomes, 0 ≤ mass i
  /-- The global bound applies also along segments appended to a record. -/
  contraction : ∀ i ∈ outcomes, ∀ C ∈ parts i, LipschitzWith 1 (probe i C)

namespace Experiment

variable (E : Experiment X Ω)

/-- Total mass of (6) at a position, including its padding requirement.
Each outcome contributes at most once, even if several parts work. -/
def record (Q : ℝ → X) (o : X) (V : Set X) (a R ℓ L t : ℝ) : ℝ :=
  ∑ i ∈ E.outcomes, (recordPositions Q o V (E.parts i) (E.probe i) a R ℓ L).indicator
    (fun _ => E.mass i) t

/-- The success probability from (3) in the original metric. It depends
on the demand length as well as its center. -/
def success (o x : X) (V : Set X) (a A d κ R : ℝ) : ℝ :=
  ∑ i ∈ E.outcomes, (successes o x V E.parts E.probe a A d κ R).indicator E.mass i

/-- Normalization suffices for the probability bounds in `Table`. -/
theorem record_bounds (htotal : ∑ i ∈ E.outcomes, E.mass i = 1) (t : ℝ) :
    0 ≤ E.record Q o V a R ℓ L t ∧ E.record Q o V a R ℓ L t ≤ 1 := by
  constructor
  · exact sum_nonneg fun i hi => Set.indicator_apply_nonneg fun _ => E.nonneg i hi
  · refine le_trans ?_ htotal.le
    exact sum_le_sum fun i hi => Set.indicator_apply_le' (fun _ => le_rfl)
      (fun _ => E.nonneg i hi)

/-- The union over parts is measurable for each outcome. Summing
indicators introduces no joint measurability condition on the tests. -/
theorem measurable_record (hV : V.Finite) (hparts : ∀ i ∈ E.outcomes, (E.parts i).Finite)
    (hQ : Continuous Q) : Measurable (E.record Q o V a R ℓ L) := by
  unfold record
  exact Finset.measurable_fun_sum _ fun i hi => measurable_const.indicator
    (measurableSet_recordPositions hV (hparts i hi) hQ
      (fun C hC => (E.contraction i hi C hC).continuous))

/-- Restricting the success sum to fewer available tests only lowers it. -/
theorem success_nonneg (x : X) (d : ℝ) : 0 ≤ E.success o x V a A d κ R :=
  sum_nonneg fun i hi => Set.indicator_apply_nonneg fun _ => E.nonneg i hi

/-- For a successful batch one may keep just one part per outcome.
Its record events are included in the union defining the full probability.
The probes `u` may be given by a separate explicit formula on that batch. -/
theorem counted {S : Finset Ω} {C : Ω → Set X} {u : Ω → X → ℝ}
    (hS : S ⊆ E.outcomes) (hC : ∀ i ∈ S, C i ∈ E.parts i)
    (hu : ∀ i ∈ S, u i = E.probe i (C i)) (t : ℝ) :
    (∑ i ∈ S, (RecordContact.recordEvent Q o V (C i) (u i ∘ Q) a R ℓ L).indicator
      (fun _ => E.mass i) t) ≤ E.record Q o V a R ℓ L t := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun i =>
      (recordPositions Q o V (E.parts i) (E.probe i) a R ℓ L).indicator
        (fun _ => E.mass i) t) hS fun i hi _ =>
          Set.indicator_apply_nonneg fun _ => E.nonneg i hi)
  refine sum_le_sum fun i hi => ?_
  rw [hu i hi]
  exact Set.indicator_le_indicator_apply_of_subset
    (fun _ ht => ⟨C i, hC i hi, ht⟩) (E.nonneg i (hS hi))

end Experiment

/-- Values used in the selection of a demand with first endpoint `x` and
distance `d`. The two indexing variables of the experiment are the level
and the auxiliary test. Coincident centers may have different lengths. -/
def mark (E : ℕ → ℕ → Experiment X Ω) (ψ : ℕ → X → ℝ)
    (o : X) (V : Set X) (a A κ : ℝ) (x : X) (d : ℝ) : Mark where
  length := d
  weight j := ψ j x
  success j n := (E j n).success o x V a A d κ (scale j)

/-- Equations (4) and (5) on the common finite test list. The intermediate
sum includes every level in the open interval, even if its cutoff vanishes
at a particular position of a walk. This predicate is independent of Q. -/
def chosen (levels tests : Finset ℕ) (M J H : ℝ) (x : Mark) : Prop :=
  (∑ j ∈ levels with M * x.length < scale j ∧ J * x.length ≤ x.weight j * scale j ∧
      (∑ i ∈ levels with M * x.length < scale i ∧ i < j, x.weight i) ≤ H,
    x.weight j * ∑ n ∈ selectionBand tests (x.weight j), x.success j n) < 1

variable {T : Table} {E : ℕ → ℕ → Experiment X Ω} {ψ : ℕ → X → ℝ}

/-- The entire mark input for the walk estimate. The numerical hypotheses
are those used by `WitnessTransfer.transfer_bounds`. The same demand
identified by `hnear` supplies all weight and probability comparisons at
larger radii. No selection of centers measurable in time is needed. -/
theorem hasMarks (hseg : HasSegments X) (hQ : LipschitzOnWith 1 Q (Set.Icc 0 T.L))
    (ha : a ≤ 1) (hA : 1 ≤ A) (hκ : κ ≤ 1) (hW : 0 ≤ W)
    (hb : 0 < b) (hcost : 4 * b ≤ κ) (hJ : 100 * A ≤ T.J * W)
    (hψ : ∀ j ∈ T.levels, ∀ x, 0 ≤ ψ j x)
    (hlip : ∀ j ∈ T.levels, ∀ x y, |ψ j x - ψ j y| * (b * scale j) ≤ dist x y)
    (hw : ∀ j ∈ T.levels, ∀ t ∈ Set.Icc 0 T.L, T.w j t = ψ j (Q t))
    (hp : ∀ j ∈ T.levels, ∀ n ∈ T.tests, ∀ t ∈ Set.Icc 0 T.L,
      T.p j n t = (E j n).record Q o V a (scale j) (W * decay n * scale j) T.L t)
    (hnear : ∀ r ∈ T.levels, ∀ q, 0 < ψ r q →
      ∃ x ∈ V, ∃ d : ℝ, scale r ≤ d ∧ d < 2 * scale r ∧ dist q x ≤ 2 * b * scale r ∧
        chosen T.levels T.tests T.M T.J T.H (mark E ψ o V a A κ x d)) :
    T.HasMarks := by
  intro t ht r hr hpos
  change 0 < T.w r t at hpos
  rw [hw r hr t ht] at hpos
  obtain ⟨x, hx, d, hlo, hhi, hclose, hchosen⟩ := hnear r hr _ hpos
  refine ⟨mark E ψ o V a A κ x d, hlo, hhi, fun j hj => hψ j hj x,
    fun j _ n _ => (E j n).success_nonneg x d, hchosen, ?_, ?_⟩
  · intro j hj _
    change |T.w j t - ψ j x| * scale j ≤ 2 * scale r
    rw [hw j hj t ht]
    -- Clearing b first gives a scaled variation bound even at zero weights.
    apply le_of_mul_le_mul_left _ hb
    linarith only [hlip j hj (Q t) x, hclose]
  · intro j hj n hn hfar hlong
    change T.p j n t ≤ (E j n).success o x V a A d κ (scale j)
    rw [hp j hj n hn t ht]
    -- Both sums use the experiment at exactly (j,n), including its support.
    exact record_probability_le_success hseg hQ (E j n).nonneg (E j n).contraction
      ha hx hA (by linarith only [hb, hcost]) hκ T.M_ge hW hcost hJ
      (scale_pos r).le hlo hclose hfar hlong

/-! ## The clipped distance profiles of §3 -/

/-- The value is defined separately on empty levels, since
`Metric.infDist` to the empty set is zero in Mathlib. -/
def cutoff (centers : ℕ → Set X) (b : ℝ) (j : ℕ) (x : X) : ℝ := by
  classical
  exact if (centers j).Nonempty then
    max (min (2 - Metric.infDist x (centers j) / (b * scale j)) 1) 0 else 0

variable {centers : ℕ → Set X} {j : ℕ} {x : X}

/-- Clipping puts every weight in the closed unit interval. -/
theorem cutoff_bounds (centers : ℕ → Set X) (b : ℝ) (j : ℕ) (x : X) :
    0 ≤ cutoff centers b j x ∧ cutoff centers b j x ≤ 1 := by
  unfold cutoff
  split
  · exact ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Continuous profiles can be pulled back along the arclength walk. -/
theorem continuous_cutoff (centers : ℕ → Set X) (b : ℝ) (j : ℕ) :
    Continuous (cutoff centers b j) := by
  unfold cutoff
  split
  · exact ((continuous_const.sub ((Metric.continuous_infDist_pt _).div_const _)).min
      continuous_const).max continuous_const
  · exact continuous_const

/-- The scaled Lipschitz estimate used in both §§4 and 5. Clipping cannot
increase the distance between the two real values. -/
theorem cutoff_lip (centers : ℕ → Set X) (hb : 0 < b) (j : ℕ) (x y : X) :
    |cutoff centers b j x - cutoff centers b j y| * (b * scale j) ≤ dist x y := by
  have hs := mul_pos hb (scale_pos j)
  unfold cutoff
  split
  · have clip (u v : ℝ) : |max (min u 1) 0 - max (min v 1) 0| ≤ |u - v| := by
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      simpa only [sub_self, abs_zero, max_eq_left (abs_nonneg (u - v))] using
        abs_min_sub_min_le_max u 1 v 1
    refine (mul_le_mul_of_nonneg_right (clip _ _) hs.le).trans ?_
    rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos hs,
      div_mul_cancel₀ _ hs.ne', abs_sub_comm]
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      (Metric.lipschitz_infDist_pt (centers j)).dist_le_mul x y
  · simp

/-- A positive cutoff puts a selected center strictly inside the doubled
ball. This implication does not need attainment of the infimum. -/
theorem near_of_cutoff_pos (hb : 0 < b) (h : 0 < cutoff centers b j x) :
    ∃ y ∈ centers j, dist x y < 2 * b * scale j := by
  unfold cutoff at h
  split at h
  · rename_i hc
    apply (Metric.infDist_lt_iff hc).mp
    rw [mul_assoc]
    have hmin := (lt_max_iff.mp h).resolve_right (lt_irrefl _)
    exact (div_lt_iff₀ (mul_pos hb (scale_pos j))).mp
      (sub_pos.mp (lt_min_iff.mp hmin).1)
  · exact (lt_irrefl _ h).elim

/-- For the actual clipped profiles the only selection input is (5) for
a demand at each chosen center of its level. Empty levels are allowed. -/
theorem hasMarks_of_cutoff (hseg : HasSegments X) (hQ : LipschitzOnWith 1 Q (Set.Icc 0 T.L))
    (ha : a ≤ 1) (hA : 1 ≤ A) (hκ : κ ≤ 1) (hW : 0 ≤ W)
    (hb : 0 < b) (hcost : 4 * b ≤ κ) (hJ : 100 * A ≤ T.J * W)
    (hw : ∀ j ∈ T.levels, ∀ t ∈ Set.Icc 0 T.L, T.w j t = cutoff centers b j (Q t))
    (hp : ∀ j ∈ T.levels, ∀ n ∈ T.tests, ∀ t ∈ Set.Icc 0 T.L,
      T.p j n t = (E j n).record Q o V a (scale j) (W * decay n * scale j) T.L t)
    (hchosen : ∀ r ∈ T.levels, ∀ x ∈ centers r, x ∈ V ∧
      ∃ d : ℝ, scale r ≤ d ∧ d < 2 * scale r ∧
        chosen T.levels T.tests T.M T.J T.H (mark E (cutoff centers b) o V a A κ x d)) :
    T.HasMarks := by
  refine hasMarks hseg hQ ha hA hκ hW hb hcost hJ
    (fun j _ x => (cutoff_bounds centers b j x).1)
    (fun j _ => cutoff_lip centers hb j) hw hp ?_
  intro r hr q hpos
  obtain ⟨x, hx, hclose⟩ := near_of_cutoff_pos hb hpos
  obtain ⟨hxV, d, hlo, hhi, hs⟩ := hchosen r hr x hx
  exact ⟨x, hxV, d, hlo, hhi, hclose.le, hs⟩

#print axioms Experiment.record_bounds
#print axioms Experiment.measurable_record
#print axioms Experiment.success_nonneg
#print axioms Experiment.counted
#print axioms hasMarks
#print axioms cutoff_bounds
#print axioms continuous_cutoff
#print axioms cutoff_lip
#print axioms near_of_cutoff_pos
#print axioms hasMarks_of_cutoff

end GNRS.Windows.SelectedCenters
