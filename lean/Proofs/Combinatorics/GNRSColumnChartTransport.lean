import Proofs.Combinatorics.GNRSColumnChartSteps
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Exact label transport at a winning height branch

This is the change of coordinates in the pinned `sets.tex`, lines 56–91.
An execution is finite, so we can append one independent fair sign at
each height rebase instead of taking an infinite product at the start.
The fresh sign is shared by all points in the rebased chart. All unchanged
charts extend by projection on the *same* product space.

The field in a height branch has already been multiplied by κ. We use a
slope bound of 1/2, which includes the height shields of Appendix A.
-/

noncomputable section
namespace GNRS.Column
open MeasureTheory Set

/-- The two signs act oppositely on a height displacement. -/
def withSign (s : Bool) (u : ℝ) : ℝ := if s then u else -u

/-- A height branch in the actual field orientation, measured in
threshold units. -/
structure HeightBranch where
  /-- Displacement as a function of height. -/
  shift : ℝ → ℝ
  /-- Uniform vertical slope bound after scaling by κ. -/
  slope : ∀ x y, |shift x - shift y| ≤ |x - y| / 2

namespace HeightBranch

variable (B : HeightBranch) (s : Bool)

/-- The old threshold represented by a new height t in sign s. -/
def threshold (t : ℝ) := t + withSign s (B.shift t)

/-- The two pointwise distortions have opposite signs. -/
lemma mean (t : ℝ) : B.threshold false t + B.threshold true t = 2 * t := by
  simp only [threshold, withSign, Bool.false_eq_true, ↓reduceIte]
  ring

/-- Each increment of the new height is distorted by factors between
1/2 and 3/2. -/
lemma increase {a b : ℝ} (h : a ≤ b) :
    (b - a) / 2 ≤ B.threshold s b - B.threshold s a ∧
      B.threshold s b - B.threshold s a ≤ 2 * (b - a) := by
  have ha := B.slope b a
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at ha
  obtain ⟨hl, hu⟩ := abs_le.mp ha
  cases s <;> simp [threshold, withSign] <;> constructor <;> linarith

lemma strict : StrictMono (B.threshold s) := by
  intro a b h
  linarith only [h, (B.increase s h.le).1]

lemma lip (x y : ℝ) : |B.threshold s x - B.threshold s y| ≤ 2 * |x - y| := by
  rcases le_total x y with h | h
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr ((B.strict s).monotone h))]
    exact (B.increase s h).2
  · rw [abs_of_nonneg (sub_nonneg.mpr ((B.strict s).monotone h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact (B.increase s h).2

/-- The lower increment bound gives explicit endpoints straddling any
target value. Continuity and the intermediate value theorem supply the
inverse, without any differentiability of the height branch. -/
lemma onto : Function.Surjective (B.threshold s) := by
  have cont : Continuous (B.threshold s) := by
    apply (LipschitzWith.of_dist_le' (K := 2) ?_).continuous
    intro x y
    simpa only [Real.dist_eq] using B.lip s x y
  intro y
  let u := 2 * |y - B.threshold s 0|
  have hu : 0 ≤ u := mul_nonneg (by norm_num) (abs_nonneg _)
  have ab : -u ≤ u := by linarith
  have left := (B.increase s (show -u ≤ 0 by linarith)).1
  have right := (B.increase s hu).1
  have both : y ∈ Icc (B.threshold s (-u)) (B.threshold s u) := by
    obtain ⟨lo, hi⟩ := abs_le.mp (le_refl |y - B.threshold s 0|)
    dsimp [u] at left right ⊢
    constructor <;> linarith
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc ab cont.continuousOn both
  exact ⟨x, hx⟩

/-- The actual forward rebase used in the chronological step estimate. -/
def rebase : Rebase where
  φ := StrictMono.orderIsoOfSurjective _ (B.strict s) (B.onto s)
  lip := B.lip s

end HeightBranch

namespace Chart

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Equal mass on the two possible fresh signs. -/
def fair : Measure Bool := Real.toNNReal (1 / 2) • Measure.count

instance fair_finite : IsFiniteMeasure fair := by unfold fair; infer_instance

lemma fair_singleton (s : Bool) : fair {s} = ENNReal.ofReal (1 / 2) := by
  rw [fair, smul_apply, Measure.count_singleton]
  change ENNReal.ofReal (1 / 2) * 1 = _
  exact mul_one _

instance fair_probability : IsProbabilityMeasure fair where
  measure_univ := by
    have cover : (univ : Set Bool) = {false} ∪ {true} := by
      ext b
      cases b <;> simp
    rw [cover, measure_union (by simp) (measurableSet_singleton _),
      fair_singleton, fair_singleton, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

/-- Adjoin the unused sign coordinate to a real label with Lebesgue
distribution on all bounded intervals. -/
def fresh (Z : Ω → ℝ) (law : ∀ a b : ℝ, a ≤ b →
    MeasurableSet {ω | a ≤ Z ω ∧ Z ω < b} ∧
    μ {ω | a ≤ Z ω ∧ Z ω < b} = ENNReal.ofReal (b - a)) :
    Chart (μ.prod fair) where
  Z p := Z p.1
  sign := Prod.snd
  band s a b hab := by
    have eq : {p : Ω × Bool | p.2 = s ∧ a ≤ Z p.1 ∧ Z p.1 < b} =
        {ω | a ≤ Z ω ∧ Z ω < b} ×ˢ {s} := by
      ext p
      simp [and_comm]
    obtain ⟨hm, he⟩ := law a b hab
    rw [eq]
    refine ⟨hm.prod (measurableSet_singleton _), ?_⟩
    rw [Measure.prod_prod, he, fair_singleton, ← ENNReal.ofReal_mul (sub_nonneg.mpr hab)]
    congr 1
    ring

/-- The original chart on the real line with its first fair sign. -/
def initial : Chart ((volume : Measure ℝ).prod fair) :=
  fresh id fun _ _ _ => ⟨measurableSet_Ico, Real.volume_Ico⟩

/-- Old identifiers that persist when another chart rebases ignore
the appended sign. Their joint distributions remain unchanged. -/
def extend (C : Chart μ) : Chart (μ.prod fair) where
  Z p := C.Z p.1
  sign p := C.sign p.1
  band s a b hab := by
    have eq : {p : Ω × Bool | C.sign p.1 = s ∧ a ≤ C.Z p.1 ∧ C.Z p.1 < b} =
        {ω | C.sign ω = s ∧ a ≤ C.Z ω ∧ C.Z ω < b} ×ˢ (univ : Set Bool) := by
      ext p
      simp
    obtain ⟨hm, he⟩ := C.band s a b hab
    rw [eq]
    exact ⟨hm.prod MeasurableSet.univ, by rw [Measure.prod_prod, measure_univ, mul_one, he]⟩

/-- Apply the inverse map indexed by the *old* sign. -/
def moved (C : Chart μ) (B : HeightBranch) (ω : Ω) : ℝ :=
  (B.rebase (C.sign ω)).φ.symm (C.Z ω)

/-- Pull each interval back through the old sign's increasing map.
The average of the two old interval lengths equals the new length. -/
theorem moved_interval (C : Chart μ) (B : HeightBranch) (a b : ℝ) (hab : a ≤ b) :
    MeasurableSet {ω | a ≤ C.moved B ω ∧ C.moved B ω < b} ∧
    μ {ω | a ≤ C.moved B ω ∧ C.moved B ω < b} = ENNReal.ofReal (b - a) := by
  have eq : {ω | a ≤ C.moved B ω ∧ C.moved B ω < b} =
      {ω | B.threshold (C.sign ω) a ≤ C.Z ω ∧ C.Z ω < B.threshold (C.sign ω) b} := by
    ext ω
    simp only [mem_ofPred_eq, moved, OrderIso.le_symm_apply, OrderIso.symm_apply_lt]
    rfl
  rw [eq]
  obtain ⟨hm, he⟩ := C.interval (fun s => B.threshold s a)
    (fun s => B.threshold s b) (fun s => (B.strict s).monotone hab)
  refine ⟨hm, he.trans ?_⟩
  apply congrArg ENNReal.ofReal
  linarith only [B.mean a, B.mean b]

/-- A new constant chart at a winning height-only branch. -/
def record (C : Chart μ) (B : HeightBranch) : Chart (μ.prod fair) :=
  fresh (C.moved B) (C.moved_interval B)

/-- Rebasing preserves the exact activity set for every label. In
particular, threshold ties are still inactive. -/
theorem record_test (C : Chart μ) (B : HeightBranch) (p : Ω × Bool) (t : ℝ) :
    (C.record B).Z p < t ↔ C.Z p.1 < B.threshold (C.sign p.1) t :=
  (B.rebase (C.sign p.1)).φ.symm_apply_lt

end Chart

#print axioms HeightBranch.mean
#print axioms HeightBranch.increase
#print axioms HeightBranch.strict
#print axioms HeightBranch.lip
#print axioms HeightBranch.onto
#print axioms HeightBranch.rebase
#print axioms Chart.fair_finite
#print axioms Chart.fair_probability
#print axioms Chart.fair_singleton
#print axioms Chart.fresh
#print axioms Chart.initial
#print axioms Chart.extend
#print axioms Chart.moved_interval
#print axioms Chart.record
#print axioms Chart.record_test

end GNRS.Column
