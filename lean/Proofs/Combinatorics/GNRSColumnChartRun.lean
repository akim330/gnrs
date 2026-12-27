import Proofs.Combinatorics.GNRSColumnChartMass

/-!
# Choosing the common chart in a finite execution

For a fixed execution, system and label space, run the argument of
Appendix A from *local* update records. The identifier, recorded field
and transverse magnitude of every point are explicit. A coarse split
blocks all subsequent coarse clipping on the ball. We prove this by
induction, including the possibility that the ball never splits or
that there are no coarse steps at all.

These are deterministic facts about a schedule. Constructing the local
proposals, proving their field bounds and estimating their probabilities
of success are distinct obligations. The label space can already include
all the finitely many sign extensions in `GNRSColumnChartTransport`.
-/

noncomputable section
namespace GNRS.Column
open MeasureTheory

variable {X I Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Point data after a scale has been processed. The identifier selects
the chart. Different identifiers can still use the same label functions. -/
structure Frame (X I : Type*) (μ : Measure Ω) where
  /-- Current chart identifier. -/
  name : X → I
  /-- One pair of label functions per identifier. -/
  vars : I → Chart μ
  /-- Current field, already scaled by κ. -/
  field : X → ℝ
  /-- Fixed absolute transverse coordinate in an ordered chart.
  This can be set to zero in ordinary charts. -/
  transv : X → ℝ

namespace Frame

variable (F : Frame X I μ)

/-- Coordinates used at a point. -/
def chart (v : X) := F.vars (F.name v)

/-- Current threshold of one point. -/
def threshold (H : X → ℝ) (ω : Ω) (v : X) :=
  H v + withSign ((F.chart v).sign ω) (F.field v)

/-- Unrefined activity in this frame. -/
def active (H : X → ℝ) (ω : Ω) (v : X) := (F.chart v).Z ω < F.threshold H ω v

/-- The closed ball is covered by one identifier. -/
def common (d : X → X → ℝ) (x : X) (r : ℝ) :=
  ∀ v, d x v ≤ r → F.name v = F.name x

end Frame

variable {d : X → X → ℝ} {H : X → ℝ} {x : X} {r s S : ℝ}
  {F G L : Frame X I μ} {P : X → ℝ}

/-- A single scale's record. P is the updated field in the old chart,
before winning formulas are recorded. The bounds use the worst constants
from the main, secondary and ordered updates separately. -/
structure Update (d : X → X → ℝ) (H : X → ℝ) (s : ℝ)
    (F G : Frame X I μ) (P : X → ℝ) : Prop where
  /-- Positive scale. -/
  pos : 0 < s
  /-- One update's local amplitude bound in the current coordinates. -/
  move : ∀ v, |P v - F.field v| ≤ 4 * s / 1000000
  /-- Transient slope before rebasing. Only a short geodesic in one
  old identifier is needed to apply this bound. -/
  slope : ∀ x v, 10 * d x v ≤ s → F.common d x (d x v) →
    |P v - P x| ≤ d x v / 10000
  /-- A height winner rebases the chart. All other winners keep the
  old label functions and use the identity rebase. -/
  record : ∀ ω v, ∃ f : Rebase,
    f.φ ((G.chart v).Z ω) = (F.chart v).Z ω ∧
    f.φ (G.threshold H ω v) = H v + withSign ((F.chart v).sign ω) (P v)
  /-- A nearby different identifier rules out both types of clipping.
  Only an ordered increment can act. A nonzero increment requires the
  stated support and has amplitude proportional to the distance to
  any point outside the region. -/
  boundary : ∀ v w, d v w ≤ s → F.name w ≠ F.name v →
    G.name v = F.name v ∧ G.chart v = F.chart v ∧ G.transv v = F.transv v ∧
      G.field v = P v ∧ (P v = F.field v ∨
        (s / 20000000000 < F.transv v ∧ F.transv v < 10 * s ∧
          |P v - F.field v| ≤ 10 * d v w / 1000000))

/-- A finite execution with first scale at most S. The numerical bound
on spacing is exactly the one used in `CoarseSteps`. -/
inductive Run (d : X → X → ℝ) (H : X → ℝ) :
    ℝ → Frame X I μ → Frame X I μ → Prop
  | done {S : ℝ} {F : Frame X I μ} : Run d H S F F
  | step {S s : ℝ} {F G L : Frame X I μ} {P : X → ℝ} (size : s ≤ S) (u : Update d H s F G P)
      (rest : Run d H (s / 200000000000) G L) : Run d H S F L

lemma withSign_sub (σ : Bool) (h p q : ℝ) :
    |(h + withSign σ p) - (h + withSign σ q)| = |p - q| := by
  cases σ <;> simp [withSign]
  rw [show -p + q = q - p by ring, abs_sub_comm]

namespace Run

/-- The chart at each point preserves the signed-mass history from
the initial frame. Activity sets agree exactly across rebasings. -/
theorem history (R : Run d H S F L) (v : X) {A : Set Ω}
    (init : History μ (H v) A {ω | F.active H ω v}) :
    History μ (H v) A {ω | L.active H ω v} := by
  induction R with
  | done => exact init
  | @step S s F G L P _ u _ ih =>
    apply ih
    have eq : {ω | G.active H ω v} = (F.chart v).region (H v) (P v) := by
      ext ω
      obtain ⟨f, hz, ht⟩ := u.record ω v
      change (G.chart v).Z ω < G.threshold H ω v ↔
        (F.chart v).Z ω < H v + withSign ((F.chart v).sign ω) (P v)
      rw [← hz, ← ht, f.φ.lt_iff_lt]
    rw [eq]
    exact .update (F.chart v) (F.field v) (P v) init

/-- A tail consisting only of fine scales is a pointwise record for
every label, starting at the declared scale bound. -/
theorem fine (R : Run d H S F L) (ω : Ω) (v : X) {a : ℝ} (cap : S ≤ a) :
    FineSteps a ((F.chart v).Z ω) (F.threshold H ω v) (L.active H ω v) := by
  induction R generalizing a with
  | done => exact .done Iff.rfl
  | @step S s F G L P size u _ ih =>
    obtain ⟨f, hz, ht⟩ := u.record ω v
    refine .step (b := H v + withSign ((F.chart v).sign ω) (P v))
      u.pos.le (size.trans cap) ?_ f ?_
    · rw [Frame.threshold, withSign_sub]
      exact u.move v
    · rw [← hz, ← ht, f.φ.symm_apply_apply, f.φ.symm_apply_apply]
      exact ih (by linarith only [u.pos])

/-- Data after the last common field update and the first recording.
There are no more rebases among the coarse steps. -/
def Remainder (H : X → ℝ) (r S : ℝ) (F L : Frame X I μ) (ω : Ω) (v : X) : Prop :=
  ∃ b, CoarseSteps r (F.transv v) S (F.threshold H ω v) b ∧
    FineSteps (10 * r) ((F.chart v).Z ω) b (L.active H ω v)

/-- If an identifier split is already visible, every point sees a
different identifier within distance 2r. The split is preserved until
fine scales begin. Thus t stays fixed and the coarse motion estimate
applies with no dependence on the number of steps. -/
theorem after_split (R : Run d H S F L) (hr : 0 < r) (center : d x x = 0)
    (diam : ∀ v w, d x v ≤ r → d x w ≤ r → d v w ≤ 2 * r)
    (split : ¬ F.common d x r) (ω : Ω) (v : X) (hv : d x v ≤ r) :
    Remainder H r S F L ω v := by
  induction R with
  | done => exact ⟨_, .done, .done Iff.rfl⟩
  | @step S s F G L P size u rest ih =>
    by_cases coarse : 10 * r ≤ s
    · have witness (y : X) (hy : d x y ≤ r) :
          ∃ w, d y w ≤ 2 * r ∧ F.name w ≠ F.name y := by
        by_contra! bad
        exact split (fun z hz => (bad z (diam y z hy hz)).trans
          (bad x (diam y x hy (center.le.trans hr.le))).symm)
      have stable (y : X) (hy : d x y ≤ r) : G.name y = F.name y := by
        obtain ⟨w, hw, hne⟩ := witness y hy
        exact (u.boundary y w (by linarith) hne).1
      have next : ¬ G.common d x r := by
        intro h
        exact split (fun y hy => (stable y hy).symm.trans
          ((h y hy).trans (stable x (center.le.trans hr.le))))
      obtain ⟨b, hc, hf⟩ := ih next
      obtain ⟨w, hw, hne⟩ := witness v hv
      obtain ⟨_, hchart, ht, hp, move⟩ := u.boundary v w (by linarith) hne
      rw [ht, Frame.threshold, hchart, hp] at hc
      rw [hchart] at hf
      refine ⟨b, .step coarse size ?_ hc, hf⟩
      rcases move with same | ⟨hl, hu, amp⟩
      · exact .inl (by rw [same]; rfl)
      · exact .inr ⟨hl, hu, by rw [Frame.threshold, withSign_sub]; linarith⟩
    · have tail := rest.fine ω v (a := s / 4) (by linarith only [u.pos])
      obtain ⟨f, hz, ht⟩ := u.record ω v
      refine ⟨_, .done, .step (b := H v + withSign ((F.chart v).sign ω) (P v))
        u.pos.le (le_of_not_ge coarse) ?_ f ?_⟩
      · rw [Frame.threshold, withSign_sub]
        exact u.move v
      · rw [← hz, ← ht, f.φ.symm_apply_apply, f.φ.symm_apply_apply]
        exact tail

/-- Use an actual recording map to connect a transient threshold
to the first remaining step. -/
lemma compare_record (hr : 0 < r) (center : d x x = 0) (coarse : 10 * r ≤ s)
    (old : F.common d x r) (u : Update d H s F G P)
    (rest : ∀ ω v, d x v ≤ r → Remainder H r S G L ω v) :
    Nonempty (Comparison d H (L.active H) μ x r) := by
  refine ⟨Comparison.ofSteps center hr.le (F.chart x)
    (fun σ v => H v + withSign σ (P v)) ?_ ?_⟩
  · intro σ v hv
    have sl := u.slope x v (by linarith) (fun y hy => old y (hy.trans hv))
    have calc' : H v + withSign σ (P v) - (H x + withSign σ (P x)) - H v + H x =
        (0 + withSign σ (P v)) - (0 + withSign σ (P x)) := by ring
    rw [calc', withSign_sub]
    exact sl
  intro ω v hv
  have same : F.chart x = F.chart v := congrArg F.vars (old v hv).symm
  obtain ⟨b, hc, hf⟩ := rest ω v hv
  obtain ⟨f, hz, ht⟩ := u.record ω v
  refine ⟨f, G.transv v, S, b, ?_⟩
  rw [same, ← hz, ← ht, f.φ.symm_apply_apply, f.φ.symm_apply_apply]
  exact ⟨hc, hf⟩

/-- Search for the first coarse split. If the outgoing ball stays
uniform, search the tail. If there are no more coarse steps, compare
before recording the very last coarse update. This convention also
works for no split, since the first recording costs at most a factor two.
The alternative on the right means the entire schedule is fine. -/
theorem first (R : Run d H S F L) (hr : 0 < r) (center : d x x = 0)
    (diam : ∀ v w, d x v ≤ r → d x w ≤ r → d v w ≤ 2 * r)
    (old : F.common d x r) :
    Nonempty (Comparison d H (L.active H) μ x r) ∨
      ∀ ω v, FineSteps (10 * r) ((F.chart v).Z ω) (F.threshold H ω v) (L.active H ω v) := by
  induction R with
  | done => exact .inr (fun _ _ => .done Iff.rfl)
  | @step S s F G L P size u rest ih =>
    by_cases coarse : 10 * r ≤ s
    · left
      by_cases same : G.common d x r
      · rcases ih same with cmp | small
        · exact cmp
        exact compare_record (S := 0) hr center coarse old u
          (fun ω v _ => ⟨_, .done, small ω v⟩)
      exact compare_record hr center coarse old u (rest.after_split hr center diam same)
    · right
      exact fun ω v => (Run.step le_rfl u rest).fine ω v (le_of_not_ge coarse)

/-- From the initial common zero-field chart, every closed ball admits
one comparison valid for every label. In the all-fine case we use the
initial variables, even if the schedule is empty. -/
theorem comparison (R : Run d H S F L) (hr : 0 < r) (center : d x x = 0)
    (nonneg : ∀ y, 0 ≤ d x y)
    (diam : ∀ v w, d x v ≤ r → d x w ≤ r → d v w ≤ 2 * r)
    (old : F.common d x r) (zero : ∀ v, F.field v = 0) :
    Nonempty (Comparison d H (L.active H) μ x r) := by
  rcases R.first hr center diam old with cmp | small
  · exact cmp
  refine ⟨Comparison.ofSteps center hr.le (F.chart x) (fun _ v => H v) ?_ ?_⟩
  · intro σ v _
    rw [show H v - H x - H v + H x = 0 by ring, abs_zero]
    linarith [nonneg v]
  intro ω v hv
  have same : F.chart x = F.chart v := congrArg F.vars (old v hv).symm
  have initial : F.threshold H ω v = H v := by simp [Frame.threshold, zero, withSign]
  rw [same]
  refine ⟨Rebase.keep, 0, 0, H v, .done, ?_⟩
  exact initial ▸ small ω v

end Run

#print axioms withSign_sub
#print axioms Run.history
#print axioms Run.fine
#print axioms Run.after_split
#print axioms Run.compare_record
#print axioms Run.first
#print axioms Run.comparison

end GNRS.Column
