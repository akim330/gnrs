import Proofs.Combinatorics.GNRSColumnChart

/-!
# The chronological displacement estimate in Appendix A

Fix a point and an individual label, including every sign used at rebases.
A step first changes the current threshold, then optionally records a new
height-only chart. The latter operation is represented here by an increasing
bijection, using the identity if no change of coordinates is necessary.
Induction from the *last* comparison backwards pays the Lipschitz factor
only on later motion. Thus the estimate is independent of schedule length
and uses no bounds on the derivatives of the inverse maps.

The records in this file start immediately after the transient field update
of the first coarse split, or at the end of all coarse steps if there is
no split. The file proves the displacement bound from local step data.
It does not construct the planar updates or prove their geometric inputs.
-/

noncomputable section
namespace GNRS.Column
open MeasureTheory

/-- A rebase map sends a new threshold to the corresponding old one.
Its inverse is used *only* to specify the new data, not to bound errors. -/
structure Rebase where
  /-- Strictly increasing bijection, with ties transported exactly. -/
  φ : ℝ ≃o ℝ
  /-- Uniform forward bound, including the case of a height shield. -/
  lip : ∀ a b, |φ a - φ b| ≤ 2 * |a - b|

/-- Recording a spatial formula or keeping the same identifier. -/
def Rebase.keep : Rebase where
  φ := OrderIso.refl _
  lip a b := by
    change |a - b| ≤ _
    linarith [abs_nonneg (a - b)]

/-- An execution on scales strictly below 10r. The parameters are an
upper bound on the first scale, current label coordinate, current
threshold and final activity, respectively. Each local update moves
the threshold by at most 4κs, with κ ≤ 10⁻⁶, and the next scale is
at most a quarter of this one. -/
inductive FineSteps : ℝ → ℝ → ℝ → Prop → Prop
  | done {S z a : ℝ} {p : Prop} (test : p ↔ z < a) : FineSteps S z a p
  | step {S z a b s : ℝ} {p : Prop} (hs : 0 ≤ s) (bound : s ≤ S)
      (move : |b - a| ≤ 4 * s / 1000000) (f : Rebase)
      (next : FineSteps (s / 4) (f.φ.symm z) (f.φ.symm b) p) :
      FineSteps S z a p

/-- Returning the comparison to the preceding chart costs at most twice
the residual error, regardless of the sign used in this particular step. -/
theorem Rebase.pull (f : Rebase) {z a e : ℝ} {p : Prop}
    (test : p ↔ f.φ.symm z < f.φ.symm a + e) :
    ∃ δ : ℝ, |δ| ≤ 2 * |e| ∧ (p ↔ z < a + δ) := by
  refine ⟨f.φ (f.φ.symm a + e) - a, ?_, ?_⟩
  · simpa using f.lip (f.φ.symm a + e) (f.φ.symm a)
  · rw [test, f.φ.symm_apply_lt, add_sub_cancel]

/-- Each factor two is offset by the factor four between scales.
The inductive estimate equals the sum of the worst geometric series. -/
theorem FineSteps.pull {S z a : ℝ} {p : Prop} (F : FineSteps S z a p) (hS : 0 ≤ S) :
    ∃ e : ℝ, |e| ≤ 8 * S / 1000000 ∧ (p ↔ z < a + e) := by
  induction F with
  | done test => exact ⟨0, by rw [abs_zero]; linarith, by simpa using test⟩
  | @step S z a b s p hs bound move f _ ih =>
    obtain ⟨e, he, test⟩ := ih (by linarith)
    obtain ⟨δ, hδ, match'⟩ := f.pull test
    refine ⟨b - a + δ, le_trans (abs_add_le _ _) (by linarith), ?_⟩
    rw [show a + (b - a + δ) = b + δ by ring]
    exact match'

/-- Remaining coarse updates at a point after a ball has split. The
transverse field magnitude t is fixed. The nonzero case records the
support in `secondary.tex`, lines 175–222, with R = 10⁻⁸ and spacing
at least 2000/R. The coarse motion bound uses distance at most 2r to
the complement and λ ≤ 1. S bounds the first scale from above. -/
inductive CoarseSteps (r t : ℝ) : ℝ → ℝ → ℝ → Prop
  | done {S a : ℝ} : CoarseSteps r t S a a
  | step {S a b c s : ℝ} (scale : 10 * r ≤ s) (bound : s ≤ S)
      (move : b = a ∨ (s / 20000000000 < t ∧ t < 10 * s ∧ |b - a| ≤ 20 * r / 1000000))
      (next : CoarseSteps r t (s / 200000000000) b c) :
      CoarseSteps r t S a c

/-- As soon as a scale acts nontrivially, its lower support bound puts
the fixed transverse magnitude above the support of *every* later step.
The second conjunct makes this argument available by induction. -/
theorem CoarseSteps.bound {r t S a c : ℝ} (C : CoarseSteps r t S a c) (hr : 0 ≤ r) :
    |c - a| ≤ 20 * r / 1000000 ∧ (10 * S ≤ t → c = a) := by
  induction C with
  | done => exact ⟨by rw [sub_self, abs_zero]; linarith, fun _ => rfl⟩
  | step scale bound move _ ih =>
    rcases move with rfl | ⟨hl, hu, small⟩
    · exact ⟨ih.1, fun h => ih.2 (by linarith)⟩
    · exact ⟨by rw [ih.2 (by linarith)]; exact small, fun h => by linarith⟩

/-- One split record per label and point. The first rebase records the
winning formula at comparison. Further coarse steps retain coordinates
and fine steps can rebase arbitrarily often. -/
def TailSteps (r z a : ℝ) (p : Prop) : Prop :=
  ∃ (f : Rebase) (t S b : ℝ), CoarseSteps r t S (f.φ.symm a) b ∧
    FineSteps (10 * r) (f.φ.symm z) b p

/-- The two deterministic budgets, including the possible factor two at
the split itself, fit strictly within r/100 whenever r is positive. -/
theorem TailSteps.pull {r z a : ℝ} {p : Prop} (h : TailSteps r z a p) (hr : 0 ≤ r) :
    ∃ e : ℝ, |e| ≤ r / 100 ∧ (p ↔ z < a + e) := by
  obtain ⟨f, t, S, b, coarse, fine⟩ := h
  have hc := (coarse.bound hr).1
  obtain ⟨e, he, test⟩ := fine.pull (by linarith)
  let q := b - f.φ.symm a + e
  have hq := abs_add_le (b - f.φ.symm a) e
  have eq : f.φ.symm a + q = b + e := by dsimp [q]; ring
  have test' : p ↔ f.φ.symm z < f.φ.symm a + q := by rw [eq]; exact test
  obtain ⟨δ, hδ, match'⟩ := f.pull test'
  dsimp [q] at hδ
  exact ⟨δ, by linarith, match'⟩

/-- Form the comparison used by `Comparison.detector` and `Comparison.steep`
from the local slope estimate and the post-comparison step records. -/
def Comparison.ofSteps {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : X → X → ℝ} {H : X → ℝ} {active : Ω → X → Prop} {x : X} {r : ℝ}
    (center : d x x = 0) (hr : 0 ≤ r) (C : Chart μ) (T : Bool → X → ℝ)
    (slope : ∀ s v, d x v ≤ r → |T s v - T s x - H v + H x| ≤ d x v / 10000)
    (steps : ∀ ω v, d x v ≤ r →
      TailSteps r (C.Z ω) (T (C.sign ω) v) (active ω v)) :
    Comparison d H active μ x r where
  center := center
  chart := C
  T := T
  slope := slope
  test ω v hv := (steps ω v hv).pull hr

#print axioms Rebase.keep
#print axioms Rebase.pull
#print axioms FineSteps.pull
#print axioms CoarseSteps.bound
#print axioms TailSteps.pull
#print axioms Comparison.ofSteps

end GNRS.Column
