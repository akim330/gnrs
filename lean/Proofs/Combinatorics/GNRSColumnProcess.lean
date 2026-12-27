import Proofs.Combinatorics.GNRSColumnChartRun
import Proofs.Combinatorics.GNRSColumnGeometryMetric
import Proofs.Combinatorics.GNRSColumnGeometryActive
import Proofs.Combinatorics.GNRSColumnAverage

/-!
# From local chart updates on rooted columns to finite component laws

The column pseudometric has distinct representatives for each switch.
We prove exact agreement of activity on its zero classes, including
threshold ties. A comparison on positive-radius balls alone would
leave open a null event. The proof instead works at each individual
step. After a split of a zero class no further motion is possible there.

This file uses the local hypotheses of `Update`. No uniformity, success
probability or distribution on the schedules is needed here.
-/

noncomputable section
namespace GNRS.Column
open MeasureTheory SimpleGraph Problem

variable {X I Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {d : X → X → ℝ} {H : X → ℝ} {s S : ℝ} {P : X → ℝ} {F G L : Frame X I μ}

/-- The decision in the recorded frame equals the transient decision
pointwise. Strict monotonicity takes care of exact ties. -/
theorem Update.test_old (u : Update d H s F G P) (ω : Ω) (x : X) :
    G.active H ω x ↔ (F.chart x).Z ω < H x + withSign ((F.chart x).sign ω) (P x) := by
  obtain ⟨f, hz, ht⟩ := u.record ω x
  rw [← hz, ← ht, f.φ.lt_iff_lt]
  rfl

/-- When the zero class of x is split, the boundary bound has right
side zero. This argument uses no relation between distinct charts. -/
theorem Update.no_move (u : Update d H s F G P) {x : X} (bad : ¬ F.common d x 0)
    (ω : Ω) : G.active H ω x ↔ F.active H ω x := by
  unfold Frame.common at bad
  push Not at bad
  obtain ⟨y, hy, ne⟩ := bad
  have eq : P x = F.field x := by
    rcases (u.boundary x y (hy.trans u.pos.le) ne).2.2.2.2 with eq | ⟨_, _, h⟩
    · exact eq
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith))
  rw [u.test_old, eq]
  rfl

/-- If the zero class is still common, a zero-distance slope estimate
forces identical transient thresholds in its common coordinates. -/
theorem Run.coincide (seq : Run d H S F L) {x y : X} (xx : d x x = 0) (xy : d x y = 0) (h : H x = H y)
    (balls : ∀ z, d x z = d y z) (ω : Ω) (same : F.active H ω x ↔ F.active H ω y) :
    L.active H ω x ↔ L.active H ω y := by
  induction seq with
  | done => exact same
  | @step S s F G L P size u rest ih =>
    apply ih
    by_cases c : F.common d x 0
    · have eq : F.chart y = F.chart x := congrArg F.vars (c y xy.le)
      have slope := u.slope x y (by rw [xy, mul_zero]; exact u.pos.le) (by rwa [xy])
      rw [xy, zero_div] at slope
      have field := sub_eq_zero.mp (abs_nonpos_iff.mp slope)
      rw [u.test_old, u.test_old, eq, h, field]
    · have bad : ¬ F.common d y 0 := by
        intro cy
        exact c (fun z hz => (cy z (by rwa [← balls])).trans
          (cy x (by rw [← balls, xx])).symm)
      rw [u.no_move c, u.no_move bad]
      exact same

namespace Root.Links
variable {V : Type*} {J : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root J l o} {D : R.Links}

/-- Local update data on the disjoint union of whole height lines.
The law is constructed below, without any component data as input. -/
structure Process (D : R.Links) where
  /-- Label space, with fresh signs included from the start. -/
  Label : Type
  /-- All charts use the same label space. -/
  measurable : MeasurableSpace Label
  /-- Common label measure, typically infinite. -/
  μ : Measure Label
  /-- Chart identifiers chosen independently of the evaluated label. -/
  Id : Type
  /-- The initial and final frames of the same execution. -/
  first : Frame (R.Index × ℝ) Id μ
  last : Frame (R.Index × ℝ) Id μ
  /-- The initial frame uses just one identifier. -/
  one : ∀ p q, first.name p = first.name q
  /-- The initial field vanishes. -/
  zero : ∀ p, first.field p = 0
  /-- Upper bound for the first scale. -/
  size : ℝ
  /-- All updates in their actual chronological order. -/
  run : Run D.metric Prod.snd size first last

attribute [instance] Process.measurable
namespace Process
variable (P : Process D)

/-- One initial chart for every point of every column. -/
def start : Chart P.μ := P.first.chart (.inl o, 0)

lemma initial (p : R.Index × ℝ) :
    {ω | P.first.active Prod.snd ω p} = P.start.region p.2 0 := by
  have eq : P.first.chart p = P.start := congrArg P.first.vars (P.one p _)
  ext ω
  simp only [Frame.active, Frame.threshold, eq, P.zero]
  rfl

lemma history (p : R.Index × ℝ) :
    History P.μ p.2 (P.start.region p.2 0) {ω | P.last.active Prod.snd ω p} := by
  apply P.run.history
  rw [P.initial]
  exact .start (P.start.measurable_below _)

variable [Fintype V]

/-- Restrict the comparison argument to the representative metric. -/
lemma compare (x : R.Index × ℝ) {r : ℝ} (hr : 0 < r) :
    Nonempty (Comparison D.metric Prod.snd (P.last.active Prod.snd) P.μ x r) := by
  refine P.run.comparison hr (D.metric_self x) (D.metric_nonneg x) ?_
    (fun v _ => P.one v x) P.zero
  intro v w hv hw
  linarith only [D.metric_triangle v x w, D.metric_symm v x, hv, hw]

/-- Activity is monotone along the entire height line, even when the
endpoints have different final chart identifiers. -/
lemma nested (i : R.Index) :
    Monotone fun t : ℝ => {ω | P.last.active Prod.snd ω (i,t)} := by
  intro t u h
  rcases h.eq_or_lt with e | e
  · exact e ▸ Set.Subset.rfl
  obtain ⟨C⟩ := P.compare (i,t) (sub_pos.mpr e)
  have dist := D.line_metric i t u
  rw [abs_of_pos (sub_pos.mpr e)] at dist
  exact fun ω => C.steep (sub_pos.mpr e) dist (by dsimp; linarith) ω

/-- Switch consistency follows pointwise from the local update rules. -/
lemma agree {i j : R.Index} {t : ℝ} (sw : D.Switch i j t) :
    {ω | P.last.active Prod.snd ω (i,t)} = {ω | P.last.active Prod.snd ω (j,t)} := by
  ext ω
  apply P.run.coincide (D.metric_self _) (D.switch_metric sw) rfl _ ω
  · exact (Set.ext_iff.mp ((P.initial (i,t)).trans (P.initial (j,t)).symm)) ω
  · intro z
    linarith only [D.metric_triangle (i,t) (j,t) z, D.metric_triangle (j,t) (i,t) z,
      D.switch_metric sw, D.metric_symm (i,t) (j,t)]

/-- Measurability follows from the finite update histories. -/
def activity : Activity D P.Label where
  region i t := {ω | P.last.active Prod.snd ω (i,t)}
  meas i t := (P.history (i,t)).balanced.right
  nested := P.nested
  agree := P.agree

/-- The actual system on the graph vertices. -/
def output (split : Bool) := P.activity.system P.μ split

lemma vertex_set (split : Bool) (x : V) :
    (P.output split).onSet x = P.activity.region (.inl x) (distance J l o x) := by
  ext ω
  exact P.activity.system_active P.μ split ω x

/-- Pull the whole-ball comparison back along the actual vertex
isometry. In particular the chart used is the same for every vertex. -/
lemma compared (split : Bool) :
    (P.output split).Compared (distance J l) (distance J l o) := by
  intro x r hr
  let f (y : V) : R.Index × ℝ := (.inl y, distance J l o y)
  obtain ⟨C⟩ := P.compare (f x) hr
  have eq (y : V) : D.metric (f x) (f y) = distance J l x y := D.vertex_metric _ _
  refine ⟨⟨R.lengths.dist_zero R.connected x, C.chart, fun s y => C.T s (f y), ?_, ?_⟩⟩
  · intro s y h
    rw [← eq]
    exact C.slope s (f y) ((eq y).le.trans h)
  · intro ω y h
    obtain ⟨e, he, test⟩ := C.test ω (f y) ((eq y).le.trans h)
    exact ⟨e, he, (P.activity.system_active P.μ split ω y).trans test⟩

/-- Both systems now have the required vertex, edge and ball records. -/
def recorded (split : Bool) : (P.output split).Recorded J l o where
  start := P.start
  vertex x := by
    rw [P.vertex_set]
    exact P.history (.inl x, distance J l o x)
  tip x y e := by
    obtain ⟨i, t, hx, hy, eq⟩ := P.activity.peak_active e
    rw [P.vertex_set, P.vertex_set]
    exact ⟨t, _, eq, P.history (i,t), hx, hy⟩
  linked := P.activity.linked P.μ split
  compared := P.compared split

/-- Supply an outcome for the finite execution average. -/
def sample (split : Bool) : Sample J l o :=
  ⟨P.Label, P.measurable, P.output split, P.recorded split⟩

theorem controlled (split : Bool) :
    Controlled (distance J l) (distance J l o) (P.output split).law :=
  (P.recorded split).controlled R.connected R.lengths

#print axioms Update.test_old
#print axioms Update.no_move
#print axioms Run.coincide
#print axioms initial
#print axioms history
#print axioms compare
#print axioms nested
#print axioms agree
#print axioms vertex_set
#print axioms compared
#print axioms recorded
#print axioms sample
#print axioms controlled

end Process
end Root.Links
end GNRS.Column
