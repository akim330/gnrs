import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Detecting unrefined activity on a whole column ball

In §3.1 of `Papers/gnrs-article.tex` the comparison uses a *single* pair of
label coordinates at every point in the closed ball. Only their values on
two bounded half-open intervals will be needed. Using half-open intervals
preserves the conventions at ties in `sets.tex`, lines 20–91 of the pinned
preprint. Nothing requires independence of the later errors.

The comparison hypotheses below refer to a fixed execution and system.
`Run.comparison` in `GNRSColumnChartRun` derives them from the update
records, including the case where the ball never splits.
-/

noncomputable section
namespace GNRS.Column
open MeasureTheory

variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A chart coordinate with Lebesgue distribution and an independent
fair sign. We ask for the joint law only on generating rectangles. -/
structure Chart (μ : Measure Ω) where
  /-- The current height label, after the preceding changes of variables. -/
  Z : Ω → ℝ
  /-- The sign selecting the current threshold. -/
  sign : Ω → Bool
  /-- Bounded intervals in either sign have half their length as mass. -/
  band : ∀ (s : Bool) (a b : ℝ), a ≤ b →
    MeasurableSet {ω | sign ω = s ∧ a ≤ Z ω ∧ Z ω < b} ∧
    μ {ω | sign ω = s ∧ a ≤ Z ω ∧ Z ω < b} = ENNReal.ofReal ((b - a) / 2)

/-- Different intervals may be selected in the two signs. Their measures
add exactly, including when either interval degenerates to a point. -/
theorem Chart.interval (C : Chart μ) (a b : Bool → ℝ) (h : ∀ s, a s ≤ b s) :
    MeasurableSet {ω | a (C.sign ω) ≤ C.Z ω ∧ C.Z ω < b (C.sign ω)} ∧
    μ {ω | a (C.sign ω) ≤ C.Z ω ∧ C.Z ω < b (C.sign ω)} =
      ENNReal.ofReal ((b false - a false + (b true - a true)) / 2) := by
  let S (s : Bool) := {ω | C.sign ω = s ∧ a s ≤ C.Z ω ∧ C.Z ω < b s}
  have cover : {ω | a (C.sign ω) ≤ C.Z ω ∧ C.Z ω < b (C.sign ω)} =
      S false ∪ S true := by
    ext ω
    cases hs : C.sign ω <;> simp [S, hs]
  have disj : Disjoint (S false) (S true) := by
    refine Set.disjoint_left.mpr fun ω hf ht => ?_
    exact Bool.false_ne_true (hf.1.symm.trans ht.1)
  obtain ⟨mf, hf⟩ := C.band false _ _ (h false)
  obtain ⟨mt, ht⟩ := C.band true _ _ (h true)
  rw [cover]
  refine ⟨mf.union mt, ?_⟩
  rw [measure_union disj mt, add_div, ENNReal.ofReal_add
    (by linarith [h false]) (by linarith [h true])]
  exact congrArg₂ (· + ·) hf ht

/-- The two pointwise estimates of `eq:comparison`. Each final threshold
is pulled back into the common chart, with error depending on the label.
The comparison threshold itself only depends on the sign and point. -/
structure Comparison (d : X → X → ℝ) (H : X → ℝ) (active : Ω → X → Prop)
    (μ : Measure Ω) (x : X) (r : ℝ) where
  /-- The center belongs to the ball. -/
  center : d x x = 0
  /-- Coordinates just before the first coarse split is recorded. -/
  chart : Chart μ
  /-- Transient threshold before recording any winning formulas. -/
  T : Bool → X → ℝ
  /-- Bound for the change of the transient field along a geodesic. -/
  slope : ∀ s v, d x v ≤ r →
    |T s v - T s x - H v + H x| ≤ d x v / 10000
  /-- The final comparison in the old coordinates, including the error. -/
  test : ∀ ω v, d x v ≤ r → ∃ e : ℝ, |e| ≤ r / 100 ∧
    (active ω v ↔ chart.Z ω < T (chart.sign ω) v + e)

namespace Comparison
variable {d : X → X → ℝ} {H : X → ℝ} {active : Ω → X → Prop}
  {x : X} {r : ℝ} (C : Comparison d H active μ x r)

include C in
/-- Even the worst two label-dependent errors cannot reverse the
order of the thresholds on a steep pair. This is before refinement
into components, so it proves an implication about activity only. -/
theorem steep (hr : 0 < r) {y : X} (hy : d x y = r)
    (hs : r / 2 ≤ H y - H x) (ω : Ω) : active ω x → active ω y := by
  obtain ⟨ex, bx, tx⟩ := C.test ω x (C.center.le.trans hr.le)
  obtain ⟨ey, by', ty⟩ := C.test ω y hy.le
  have ht := (abs_le.mp (C.slope (C.chart.sign ω) y hy.le)).1
  intro hx
  exact ty.mpr (by linarith only [ht, hs, hy, hr, (abs_le.mp bx).2, (abs_le.mp by').1, tx.mp hx])

include C in
/-- One measurable detector controls variation at *all* points of
the closed ball. In particular the witnessing point may depend on ω.
The interval has half-width 3r/2, allowing slack at both boundaries. -/
theorem detector (hr : 0 < r) (hH : ∀ v, |H v - H x| ≤ d x v) :
    ∃ S : Set Ω, MeasurableSet S ∧ μ S ≤ ENNReal.ofReal (3 * r) ∧
      ∀ ω ∉ S, ∀ v, d x v ≤ r → (active ω v ↔ active ω x) := by
  let a := fun s => C.T s x - 3 * r / 2
  let b := fun s => C.T s x + 3 * r / 2
  obtain ⟨hm, he⟩ := C.chart.interval a b (by intro s; dsimp [a, b]; linarith)
  refine ⟨_, hm, ?_, ?_⟩
  · rw [he]
    apply ENNReal.ofReal_le_ofReal
    dsimp [a, b]
    linarith
  intro ω hout v hv
  let s := C.chart.sign ω
  have agree (w : X) (hw : d x w ≤ r) :
      active ω w ↔ C.chart.Z ω < a s := by
    obtain ⟨e, eb, ht⟩ := C.test ω w hw
    obtain ⟨el, eu⟩ := abs_le.mp eb
    obtain ⟨hl, hu⟩ := abs_le.mp (hH w)
    obtain ⟨sl, su⟩ := abs_le.mp (C.slope s w hw)
    rw [ht]
    change C.chart.Z ω < C.T s w + e ↔ _
    constructor
    · intro ha
      by_contra! hn
      exact hout ⟨hn, show C.chart.Z ω < b s by dsimp [b]; linarith⟩
    · dsimp [a]
      intro h
      linarith
  exact (agree v hv).trans (agree x (C.center.le.trans hr.le)).symm

end Comparison

#print axioms Chart.interval
#print axioms Comparison.steep
#print axioms Comparison.detector

end GNRS.Column
