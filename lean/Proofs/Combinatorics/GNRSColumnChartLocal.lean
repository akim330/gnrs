import Proofs.Combinatorics.GNRSColumnChartRun
import Proofs.Combinatorics.GNRSColumnSeparationClip

/-!
# Local displacement and eligibility at one scale

The clipping formulas are from the pinned `main-packing.tex` and
`secondary.tex`. The ordered increment uses the trapezoid from
`secondary.tex`, lines 175–222, including the distance to the complement.
Its amplitude bounds use the actual support and are independent of the
number of proposals. The main cells in `GNRSColumnSeparationActive`
and the secondary groups in `GNRSColumnGeometryGroups` supply the
proposals used in the final construction.
-/

noncomputable section
namespace GNRS.Column
open MeasureTheory Separation

/-- The continuous trapezoid in the auxiliary ordered field. Its
argument is the absolute transverse coordinate divided by scale. -/
def trapezoid (u : ℝ) : ℝ :=
  max 0 (min 1 (min (20000000000 * u - 1) ((10 - u) / 2)))

lemma trapezoid_bounds (u : ℝ) : 0 ≤ trapezoid u ∧ trapezoid u ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- A nonzero increment fixes the transverse coordinate to a scale
window. Equality at either outer endpoint gives zero. -/
lemma trapezoid_support {t s : ℝ} (hs : 0 < s) (hn : trapezoid (|t| / s) ≠ 0) :
    s / 20000000000 < |t| ∧ |t| < 10 * s := by
  have pos := (trapezoid_bounds (|t| / s)).1.lt_of_ne hn.symm
  have hi := (lt_min_iff.mp ((lt_max_iff.mp pos).resolve_left (lt_irrefl _))).2
  obtain ⟨a, b⟩ := lt_min_iff.mp hi
  have hl := (lt_div_iff₀ hs).mp (show 1 / 20000000000 < |t| / s by linarith)
  exact ⟨by linarith, (div_lt_iff₀ hs).mp (by linarith)⟩

lemma abs_withSign (σ : Bool) (a : ℝ) : |withSign σ a| = |a| := by
  cases σ <;> simp [withSign]

/-- Ordered field displacement in actual threshold units. The value f
is the distance factor, equal to one for an empty complement. -/
def orderedMove (κ s t f : ℝ) (σ : Bool) : ℝ :=
  withSign σ (κ / 10^22 * (t * trapezoid (|t| / s) * f))

/-- One estimate in terms of any bound on the distance factor. Use
a = s globally and a = d(v,w) at a boundary. -/
lemma ordered_bound {κ s t f a : ℝ} {σ : Bool}
    (hs : 0 < s) (hk : 0 ≤ κ) (small : κ ≤ 1 / 1000000)
    (hf : 0 ≤ f) (fac : s * f ≤ a) (hn : orderedMove κ s t f σ ≠ 0) :
    s / 20000000000 < |t| ∧ |t| < 10 * s ∧
      |orderedMove κ s t f σ| ≤ (1 / 1000000 / 10^22) * (10 * a) := by
  have hzero : trapezoid (|t| / s) ≠ 0 := by
    intro hz
    apply hn
    simp [orderedMove, hz, withSign]
  obtain ⟨lo, hi⟩ := trapezoid_support hs hzero
  obtain ⟨tl, tu⟩ := trapezoid_bounds (|t| / s)
  have cap := (mul_le_mul_of_nonneg_left tu (abs_nonneg t)).trans
    (by simpa using hi.le : |t| * 1 ≤ 10 * s)
  have upper := mul_le_mul_of_nonneg_right cap hf
  refine ⟨lo, hi, ?_⟩
  rw [orderedMove, abs_withSign, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (div_nonneg hk (by norm_num : (0 : ℝ) ≤ 10^22)),
    abs_of_nonneg tl, abs_of_nonneg hf]
  exact mul_le_mul (div_le_div_of_nonneg_right small (by norm_num)) (by linarith)
    (mul_nonneg (mul_nonneg (abs_nonneg t) tl) hf) (by norm_num)

variable {X I Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {d : X → X → ℝ} {H : X → ℝ} {F G : Frame X I μ} {s : ℝ} {P : X → ℝ}

/-- Point where no new identifier is recorded. -/
def Retained (F G : Frame X I μ) (P : X → ℝ) (v : X) : Prop :=
  G.name v = F.name v ∧ G.chart v = F.chart v ∧ G.transv v = F.transv v ∧ G.field v = P v

/-- The four possible contributions at a point. The clipping cases use
scale units followed by multiplication by sκ and conversion back to the
old orientation. For overlapping secondary proposals only the maximizing
proposal is needed. -/
inductive LocalMove (d : X → X → ℝ) (s : ℝ) (F G : Frame X I μ)
    (P : X → ℝ) (v : X) : Prop
  | kept (keep : Retained F G P v) (same : P v = F.field v)
  | main (κ a c f h : ℝ) (σ : Bool) (hk : 0 ≤ κ) (small : κ ≤ 1 / 1000000)
      (eligible : ∀ w, d v w ≤ s → F.name w = F.name v)
      (near : c ≤ a + 1 / 100) (cap : f ≤ c + 1 + 1 / 10^27)
      (move : P v - F.field v = withSign σ (s * κ * (mainClip a f h - a)))
  | secondary (κ a c q h L α : ℝ) (σ ordinary : Bool) (w : X)
      (hk : 0 ≤ κ) (small : κ ≤ 1 / 1000000)
      (eligible : ∀ z, d w z ≤ 5 * s → F.name z = F.name w)
      (close : d w v ≤ s / 10^8)
      (near : c - a ≤ 5 * (1 / 10^8 + 10 / 10^14)) (approx : -(1 / 10^11) ≤ q)
      (move : P v - F.field v =
        withSign σ (s * κ * (max a (proposal ordinary c q h L α) - a)))
  | ordered (κ t f : ℝ) (σ : Bool) (hk : 0 ≤ κ) (small : κ ≤ 1 / 1000000)
      (keep : Retained F G P v) (value : F.transv v = |t|)
      (hf : 0 ≤ f) (bound : f ≤ 1)
      (factor : ∀ w, F.name w ≠ F.name v → s * f ≤ d v w)
      (move : P v - F.field v = orderedMove κ s t f σ)

/-- Both types of clipping have displacement less than four in scale
units before conversion to original threshold units. -/
lemma clip_bound {κ a : ℝ} {σ : Bool} (hs : 0 < s)
    (hk : 0 ≤ κ) (small : κ ≤ 1 / 1000000) (ha : 0 ≤ a) (hb : a ≤ 4) :
    |withSign σ (s * κ * a)| ≤ 4 * s / 1000000 := by
  rw [abs_withSign, abs_of_nonneg (mul_nonneg (mul_nonneg hs.le hk) ha)]
  have he := mul_le_mul (mul_le_mul_of_nonneg_left small hs.le) hb ha
    (mul_nonneg hs.le (by norm_num))
  linarith

/-- Derive the local motion estimate for all modes. A heavily
overlapped point in the secondary update still pays only once. -/
theorem LocalMove.amplitude {v : X} (m : LocalMove d s F G P v) (hs : 0 < s) :
    |P v - F.field v| ≤ 4 * s / 1000000 := by
  cases m with
  | kept _ same => rw [same, sub_self, abs_zero]; linarith
  | main κ a c f h σ hk small _ near cap move =>
    obtain ⟨lo, hi⟩ := main_size h near cap
    rw [move]
    exact clip_bound hs hk small lo (by linarith)
  | secondary κ a c q h L α σ ordinary w hk small _ _ near approx move =>
    have upper : proposal ordinary c q h L α ≤ c + 5 / 10^10 - q := by
      unfold proposal
      dsimp only
      refine (min_le_right _ _).trans ?_
      cases ordinary
      · exact le_rfl
      · exact min_le_left _ _
    rw [move]
    refine clip_bound hs hk small (sub_nonneg.mpr (le_max_left ..))
      (sub_le_iff_le_add.mpr (max_le (by linarith) ?_))
    linarith only [near, approx, upper]
  | ordered κ t f σ hk small _ _ hf bound _ move =>
    rw [move]
    by_cases zero : orderedMove κ s t f σ = 0
    · rw [zero, abs_zero]; linarith
    have h := ordered_bound hs hk small hf (mul_le_of_le_one_right hs.le bound) zero
    linarith only [hs, h.2.2]

/-- Both eligibility neighborhoods contain the whole s-ball at the
touching point. A nearby distinct identifier therefore leaves only a
possible ordered increment. -/
theorem LocalMove.boundary {v : X} (m : LocalMove d s F G P v) (hs : 0 < s)
    (tri : ∀ x y z, d x z ≤ d x y + d y z) (w : X)
    (hw : d v w ≤ s) (hne : F.name w ≠ F.name v) :
    G.name v = F.name v ∧ G.chart v = F.chart v ∧ G.transv v = F.transv v ∧
      G.field v = P v ∧ (P v = F.field v ∨
        (s / 20000000000 < F.transv v ∧ F.transv v < 10 * s ∧
          |P v - F.field v| ≤ 10 * d v w / 1000000)) := by
  cases m with
  | kept keep same => exact ⟨keep.1, keep.2.1, keep.2.2.1, keep.2.2.2, .inl same⟩
  | main _ _ _ _ _ _ _ _ eligible _ _ _ => exact (hne (eligible w hw)).elim
  | secondary _ _ _ _ _ _ _ _ _ z _ _ eligible close _ _ _ =>
    have hv := eligible v (by linarith)
    have hw' := eligible w (by linarith only [tri z v w, close, hs, hw])
    exact (hne (hw'.trans hv.symm)).elim
  | ordered κ t f σ hk small keep value hf _ factor move =>
    refine ⟨keep.1, keep.2.1, keep.2.2.1, keep.2.2.2, ?_⟩
    by_cases zero : orderedMove κ s t f σ = 0
    · exact .inl (sub_eq_zero.mp (move.trans zero))
    obtain ⟨a, b, c⟩ := ordered_bound hs hk small hf (factor w hne) zero
    rw [value]
    refine .inr ⟨a, b, ?_⟩
    rw [move]
    linarith only [c, (mul_nonneg hs.le hf).trans (factor w hne)]

/-- Two recording operations of the pinned `sets.tex`. The new sign at
a height winner can be arbitrary for the pointwise identity. Its actual
installation as an independent fair sign is in `Chart.record`. -/
inductive Recording (H : X → ℝ) (F G : Frame X I μ) (P : X → ℝ) (v : X) : Prop
  | spatial (vars : G.chart v = F.chart v) (field : G.field v = P v)
  | height (B : HeightBranch) (branch : P v = B.shift (H v))
      (zero : G.field v = 0) (coord : (G.chart v).Z = (F.chart v).moved B)

/-- Order isomorphisms act on both coordinates and thresholds. The two
changes cancel in the strict activity test, also at ties. -/
theorem Recording.exact {v : X} (h : Recording H F G P v) (ω : Ω) :
    ∃ f : Rebase, f.φ ((G.chart v).Z ω) = (F.chart v).Z ω ∧
      f.φ (G.threshold H ω v) = H v + withSign ((F.chart v).sign ω) (P v) := by
  cases h with
  | spatial vars field =>
    refine ⟨Rebase.keep, by rw [vars]; rfl, ?_⟩
    rw [Frame.threshold, vars, field]
    rfl
  | height B branch zero coord =>
    refine ⟨B.rebase ((F.chart v).sign ω), ?_, ?_⟩
    · rw [coord, Chart.moved, OrderIso.apply_symm_apply]
    · have z (s : Bool) : withSign s 0 = 0 := by simp [withSign]
      rw [Frame.threshold, zero, z, add_zero, branch]
      rfl

/-- Assemble one chronological update from the individual local
alternatives and the vertical estimate along short paths. -/
theorem Update.ofLocal (hs : 0 < s) (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (moves : ∀ v, LocalMove d s F G P v)
    (records : ∀ v, Recording H F G P v)
    (paths : ∀ x v, 10 * d x v ≤ s → F.common d x (d x v) →
      |P v - P x| ≤ d x v / 10000) : Update d H s F G P where
  pos := hs
  move v := (moves v).amplitude hs
  slope := paths
  record ω v := (records v).exact ω
  boundary v := (moves v).boundary hs tri

#print axioms trapezoid_bounds
#print axioms trapezoid_support
#print axioms abs_withSign
#print axioms ordered_bound
#print axioms clip_bound
#print axioms LocalMove.amplitude
#print axioms LocalMove.boundary
#print axioms Recording.exact
#print axioms Update.ofLocal

end GNRS.Column
