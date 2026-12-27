import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Contact with a running maximum in a GNRS window

This proves the real-variable and finite averaging steps from (11) to (12)
in §5 of `Research/GNRSChangingLengths.md`. A level missed by the entire
initial segment but reached on the final segment has a first hit there.
That hit is a record. The tilted function restricted to the record set
is nondecreasing, so an upper bound on increments makes it a contraction
there. The image covers an interval of levels. Mathlib's
`LipschitzOnWith.hausdorffMeasure_image_le` and `hausdorffMeasure_real`
therefore give the required length without differentiating a running maximum.

The averaging argument uses a finite set of successful outcomes. The success
mass and rise on each such outcome are inputs. We also verify that contact
forces the record event of §4 on a fitted, nearly minimizing walk, given
padding and the radial estimate at the starting point.
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace GNRS.RecordContact

variable {g : ℝ → ℝ} {r b t δ : ℝ}

/-- Times on the final segment `[b,t]` at which `g` is at its running maximum
since the earlier time `r`. Ties count as records. -/
def contacts (g : ℝ → ℝ) (r b t : ℝ) : Set ℝ :=
  {s ∈ Icc b t | ∀ x ∈ Icc r s, g x ≤ g s}

/-- Only continuity on the final segment is needed. For each fixed earlier
test time `x`, the condition is automatic when `s ≤ x` and closed when `s ≥ x`. -/
theorem isCompact_contacts (hg : ContinuousOn g (Icc b t)) :
    IsCompact (contacts g r b t) := by
  have heq : contacts g r b t = Icc b t ∩
      ⋂ x ∈ Ici r, (Iic x ∪ {s ∈ Icc b t | g x ≤ g s}) := by
    ext s
    rw [mem_inter_iff, mem_iInter₂]
    constructor
    · rintro ⟨hs, h⟩
      refine ⟨hs, fun x hx => ?_⟩
      rcases le_total s x with hxs | hxs
      · exact Or.inl hxs
      · exact Or.inr ⟨hs, h x ⟨hx, hxs⟩⟩
    · rintro ⟨hs, h⟩
      refine ⟨hs, fun x hx => ?_⟩
      rcases h x hx.1 with hxs | hxs
      · exact le_of_eq (congrArg g (le_antisymm hx.2 hxs))
      · exact hxs.2
  rw [heq]
  exact isCompact_Icc.inter_right (isClosed_biInter fun _ _ =>
    isClosed_Iic.union (isClosed_Icc.isClosed_le continuousOn_const hg))

/-- The first hit of every level above the earlier values is a record.
If a larger value occurred before that hit, the intermediate value theorem
would give a strictly earlier hit. -/
theorem levels_subset_image_contacts (hrb : r ≤ b) (hbt : b ≤ t)
    (hg : ContinuousOn g (Icc b t))
    (hgap : ∀ x ∈ Icc r b, g x ≤ g t - δ) :
    Ioc (g t - δ) (g t) ⊆ g '' contacts g r b t := by
  intro y hy
  have hb : g b ≤ y := (hgap b ⟨hrb, le_rfl⟩).trans hy.1.le
  obtain ⟨z, hz, hgz⟩ := intermediate_value_Icc hbt hg ⟨hb, hy.2⟩
  have hc : IsCompact (Icc b t ∩ g ⁻¹' {y}) :=
    isCompact_Icc.of_isClosed_subset
      (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨s, ⟨hs, hgs⟩, hmin⟩ := hc.exists_isLeast ⟨z, hz, hgz⟩
  change g s = y at hgs
  refine ⟨s, ⟨hs, ?_⟩, hgs⟩
  intro x hx
  rw [hgs]
  rcases le_total x b with hxb | hbx
  · exact (hgap x ⟨hx.1, hxb⟩).trans hy.1.le
  by_contra! hxy
  have hxt := hx.2.trans hs.2
  obtain ⟨w, hw, hgw⟩ := intermediate_value_Icc hbx
    (hg.mono (Icc_subset_Icc le_rfl hxt)) ⟨hb, hxy.le⟩
  have hsw : s ≤ w := hmin ⟨⟨hw.1, hw.2.trans hxt⟩, hgw⟩
  exact hxy.ne (hgw.symm.trans (congrArg g (le_antisymm hw.2 (hx.2.trans hsw))))

/-- Between records the tilted function can only increase. Hence only an
upper bound on its upward increments is needed to control its image. -/
theorem lipschitzOnWith_contacts (hrb : r ≤ b)
    (hinc : ∀ x ∈ Icc b t, ∀ y ∈ Icc b t, x ≤ y → g y - g x ≤ y - x) :
    LipschitzOnWith 1 g (contacts g r b t) := by
  apply LipschitzOnWith.of_le_add
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · exact (hy.2 x ⟨hrb.trans hx.1.1, hxy⟩).trans (le_add_of_nonneg_right dist_nonneg)
  · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)]
    linarith only [hinc y hy.1 x hx.1 hyx]

/-- A gap of `δ` between the last value and every earlier value before `b`
forces at least `δ` units of contact time in `[b,t]`. -/
theorem contact_length (hrb : r ≤ b) (hbt : b ≤ t)
    (hg : ContinuousOn g (Icc b t))
    (hinc : ∀ x ∈ Icc b t, ∀ y ∈ Icc b t, x ≤ y → g y - g x ≤ y - x)
    (hgap : ∀ x ∈ Icc r b, g x ≤ g t - δ) :
    δ ≤ volume.real (contacts g r b t) := by
  have hvol : volume (g '' contacts g r b t) ≤ volume (contacts g r b t) := by
    simpa using (lipschitzOnWith_contacts hrb hinc).hausdorffMeasure_image_le
      (show (0 : ℝ) ≤ 1 from zero_le_one)
  have h := (measure_mono (levels_subset_image_contacts hrb hbt hg hgap)).trans hvol
  have hfin : volume (contacts g r b t) ≠ ∞ := (isCompact_contacts hg).measure_lt_top.ne
  have hreal := ENNReal.toReal_mono hfin h
  rw [Real.volume_Ioc, ENNReal.toReal_ofReal', sub_sub_cancel] at hreal
  exact (le_max_left _ _).trans hreal

variable {u e : ℝ → ℝ} {a D ℓ : ℝ}

/-- The original arclength coordinates of records of the tilted probe. Here
`e s = t+s` or `e s = t-s` implements the chosen orientation, `D = BR` is
the long radius and `ℓ` is the short radius. -/
def records (e u : ℝ → ℝ) (a D ℓ : ℝ) : Set ℝ :=
  e '' contacts (fun s => u (e s) - a * s) (-D) (-ℓ) 0

/-- On the oriented final segment a contraction makes the tilted function
continuous. No constraint on the size of the tilt is needed here. -/
private theorem tilt_continuous (hu : LipschitzOnWith 1 (u ∘ e) (Icc (-ℓ) 0)) :
    ContinuousOn (fun s => u (e s) - a * s) (Icc (-ℓ) 0) :=
  hu.continuousOn.sub (continuousOn_const.mul continuousOn_id)

/-- The sets used in the expectation are Borel. -/
theorem isCompact_records (he : Isometry e)
    (hu : LipschitzOnWith 1 (u ∘ e) (Icc (-ℓ) 0)) :
    IsCompact (records e u a D ℓ) :=
  (isCompact_contacts (tilt_continuous hu)).image he.continuous

/-- Both orientations put all contacts inside the centered window. -/
theorem records_subset (he : Isometry e) (ht : e 0 = t) :
    records e u a D ℓ ⊆ Icc (t - ℓ) (t + ℓ) := by
  rintro _ ⟨s, hs, rfl⟩
  have hd : |e s - t| ≤ ℓ := by
    rw [← Real.dist_eq, ← ht, he.dist_eq, Real.dist_eq, sub_zero, abs_of_nonpos hs.1.2]
    exact neg_le.mp hs.1.1
  exact ⟨by linarith only [(abs_le.mp hd).1], by linarith only [(abs_le.mp hd).2]⟩

/-- Each contact supplies precisely the suffix inequality in (6).
The starting point is always `e (-D)`, independent of the chosen record. -/
theorem record_suffix {z : ℝ} (hz : z ∈ records e u a D ℓ) :
    ∃ s ∈ Icc (-ℓ) 0, e s = z ∧ ∀ x ∈ Icc (-D) s, a * (s - x) + u (e x) - u z ≤ 0 := by
  obtain ⟨s, hs, rfl⟩ := hz
  refine ⟨s, hs.1, rfl, fun x hx => ?_⟩
  linarith only [hs.2 x hx]

/-- Equation (11) gives the full factor `a * ℓ` in the original arclength
coordinates. Only the short final segment needs a contraction bound. -/
theorem records_length (he : Isometry e) (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ) (hD : ℓ ≤ D)
    (hu : LipschitzOnWith 1 (u ∘ e) (Icc (-ℓ) 0))
    (hrise : ∀ v ∈ Icc ℓ D, a * v ≤ u (e 0) - u (e (-v)) - a * v) :
    a * ℓ ≤ volume.real (records e u a D ℓ) := by
  have hvol (S : Set ℝ) : volume (e '' S) = volume S := by
    simpa using he.hausdorffMeasure_image (d := 1) (Or.inl zero_le_one) S
  rw [records, measureReal_def, hvol]
  refine contact_length (neg_le_neg hD) (neg_nonpos.mpr hℓ) (tilt_continuous hu) ?_ ?_
  · intro x hx y hy hxy
    have h := hu.dist_le_mul y hy x hx
    simp only [Function.comp_apply, NNReal.coe_one, one_mul, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr hxy)] at h
    linarith only [(le_abs_self _).trans h, mul_le_mul_of_nonneg_left hxy ha]
  · intro x hx
    have hv : -x ∈ Icc ℓ D := ⟨le_neg.mpr hx.2, neg_le.mp hx.1⟩
    have h := hrise (-x) hv
    rw [neg_neg] at h
    linarith only [h, mul_le_mul_of_nonneg_left hv.1 ha]

variable {Ω : Type*} {S : Finset Ω} {p : Ω → ℝ} {U : Ω → ℝ → ℝ}
  {w G : ℝ → ℝ} {m q c : ℝ}

/-- The success contribution at position `x` counts all outcomes for which
that position is a record. Outcomes in `S` may have unequal masses. -/
def recordMass (S : Finset Ω) (p : Ω → ℝ) (e : ℝ → ℝ) (U : Ω → ℝ → ℝ)
    (a D ℓ x : ℝ) : ℝ :=
  ∑ i ∈ S, (records e (U i) a D ℓ).indicator (fun _ => p i) x

/-- Average the lengths over successful outcomes. Here `m` is a uniform lower
bound for the weight on the final segment, and `G` can be any integrable
majorant of the weighted record mass on the centered interval. No measurability
of the weight itself is needed for this comparison. -/
theorem weighted_records_integral
    (he : Isometry e) (ht : e 0 = t) (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ) (hD : ℓ ≤ D)
    (hp : ∀ i ∈ S, 0 ≤ p i)
    (hu : ∀ i ∈ S, LipschitzOnWith 1 (U i ∘ e) (Icc (-ℓ) 0))
    (hrise : ∀ i ∈ S, ∀ v ∈ Icc ℓ D, a * v ≤ U i (e 0) - U i (e (-v)) - a * v)
    (hm : 0 ≤ m) (hw : ∀ s ∈ Icc (-ℓ) 0, m ≤ w (e s))
    (hG : IntegrableOn G (Icc (t - ℓ) (t + ℓ)))
    (hmajor : ∀ x ∈ Icc (t - ℓ) (t + ℓ), w x * recordMass S p e U a D ℓ x ≤ G x) :
    a * ℓ * (m * ∑ i ∈ S, p i) ≤ ∫ x in Icc (t - ℓ) (t + ℓ), G x := by
  let J := Icc (t - ℓ) (t + ℓ)
  let A := fun i => records e (U i) a D ℓ
  let f := fun i => (A i).indicator (fun _ => m * p i)
  have hmeas (i) (hi : i ∈ S) : MeasurableSet (A i) :=
    (isCompact_records he (hu i hi)).measurableSet
  have hint (i) (hi : i ∈ S) : IntegrableOn (f i) J :=
    (integrableOn_const isCompact_Icc.measure_ne_top).indicator (hmeas i hi)
  calc
    _ = ∑ i ∈ S, a * ℓ * (m * p i) := by rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ ∑ i ∈ S, ∫ x in J, f i x := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [show f i = (A i).indicator (fun _ => m * p i) from rfl,
        setIntegral_indicator (hmeas i hi), inter_eq_right.mpr
          (show A i ⊆ J from records_subset he ht), setIntegral_const, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (records_length he ha hℓ hD (hu i hi) (hrise i hi))
        (mul_nonneg hm (hp i hi))
    _ = ∫ x in J, ∑ i ∈ S, f i x := (integral_finsetSum S hint).symm
    _ ≤ _ := by
      refine setIntegral_mono_on (integrable_finsetSum S hint) hG measurableSet_Icc fun x hx => ?_
      apply le_trans _ (hmajor x hx)
      rw [recordMass, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      change (A i).indicator (fun _ => m * p i) x ≤
        w x * (A i).indicator (fun _ => p i) x
      by_cases h : x ∈ A i
      · rw [indicator_of_mem h, indicator_of_mem h]
        obtain ⟨s, hs, rfl⟩ := h
        exact mul_le_mul_of_nonneg_right (hw s hs.1) (hp i hi)
      · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]

/-- Estimate (12) with the explicit constant `1 / (a * q * c)`. The success
mass is at least `q`, and contact weights are at least `c` times the center
weight. The factor in parentheses is the centered integral divided by the
radius, as in `GNRS.Windows.average`. -/
theorem weighted_window
    (he : Isometry e) (ht : e 0 = t) (ha : 0 < a) (hℓ : 0 < ℓ) (hD : ℓ ≤ D)
    (hp : ∀ i ∈ S, 0 ≤ p i) (hq : 0 < q) (hsuccess : q ≤ ∑ i ∈ S, p i)
    (hu : ∀ i ∈ S, LipschitzOnWith 1 (U i ∘ e) (Icc (-ℓ) 0))
    (hrise : ∀ i ∈ S, ∀ v ∈ Icc ℓ D, a * v ≤ U i (e 0) - U i (e (-v)) - a * v)
    (hc : 0 < c) (hw₀ : 0 ≤ w t) (hw : ∀ s ∈ Icc (-ℓ) 0, c * w t ≤ w (e s))
    (hG : IntegrableOn G (Icc (t - ℓ) (t + ℓ)))
    (hmajor : ∀ x ∈ Icc (t - ℓ) (t + ℓ), w x * recordMass S p e U a D ℓ x ≤ G x) :
    w t ≤ 1 / (a * q * c) * ((1 / ℓ) * ∫ x in Icc (t - ℓ) (t + ℓ), G x) := by
  have hm := mul_nonneg hc.le hw₀
  have h := weighted_records_integral he ht ha.le hℓ.le hD hp hu hrise hm hw hG hmajor
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), div_mul_eq_mul_div,
    one_mul, le_div_iff₀ hℓ]
  calc
    _ = a * ℓ * (c * w t * q) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsuccess hm)
      (mul_nonneg ha.le hℓ.le)).trans h

/-- Apply (12) to just one receiving bin of nominal size `d = 2 ^ (-n)`.
The weight changes by at most one tenth of its center value. Thus the
receiving position lies in the enlarged band and has at least nine tenths
of the center weight. The right hand side uses the formula for
`GNRS.Windows.Table.receive`. -/
theorem weighted_window_band {P : ℝ → ℝ} {d : ℝ}
    (he : Isometry e) (ht : e 0 = t) (ha : 0 < a) (hℓ : 0 < ℓ) (hD : ℓ ≤ D)
    (hp : ∀ i ∈ S, 0 ≤ p i) (hq : 0 < q) (hsuccess : q ≤ ∑ i ∈ S, p i)
    (hu : ∀ i ∈ S, LipschitzOnWith 1 (U i ∘ e) (Icc (-ℓ) 0))
    (hrise : ∀ i ∈ S, ∀ v ∈ Icc ℓ D, a * v ≤ U i (e 0) - U i (e (-v)) - a * v)
    (hlo : d / 2 < w t) (hhi : w t ≤ d)
    (hnear : ∀ x ∈ Icc (t - ℓ) (t + ℓ), |w x - w t| ≤ w t / 10)
    (hprob : ∀ x ∈ Icc (t - ℓ) (t + ℓ), recordMass S p e U a D ℓ x ≤ P x)
    (hG : Integrable (fun x => if 1 / 4 * d ≤ w x ∧ w x ≤ 2 * d then w x * P x else 0)) :
    w t ≤ 1 / (a * q * (9/10)) * ((1 / ℓ) * ∫ x in Icc (t - ℓ) (t + ℓ),
      if 1 / 4 * d ≤ w x ∧ w x ≤ 2 * d then w x * P x else 0) := by
  have hw₀ : 0 ≤ w t := by linarith
  refine weighted_window he ht ha hℓ hD hp hq hsuccess hu hrise (by norm_num) hw₀
    ?_ hG.integrableOn ?_
  · intro s hs
    have hs' : e s ∈ Icc (t - ℓ) (t + ℓ) := by
      rw [← Real.closedBall_eq_Icc, Metric.mem_closedBall, ← ht, he.dist_eq, Real.dist_eq,
        sub_zero, abs_of_nonpos hs.2]
      exact neg_le.mp hs.1
    linarith only [(abs_le.mp (hnear (e s) hs')).1]
  · intro x hx
    obtain ⟨hl, hr⟩ := abs_le.mp (hnear x hx)
    have hband : 1 / 4 * d ≤ w x ∧ w x ≤ 2 * d := ⟨by linarith, by linarith⟩
    rw [ite_eq_left hband]
    exact mul_le_mul_of_nonneg_left (hprob x hx) (by linarith)

/-- Both inequalities of (6) in the original arclength coordinates.
Here `d` is the pullback of graph distance to walk positions and `ρ` is
distance to the root. The starting radial estimate follows from (10)
after the choice of orientation, since `20 * γ ≤ 1/10` suffices. -/
theorem record_witness {ρ : ℝ → ℝ} {d : ℝ → ℝ → ℝ} {R z : ℝ}
    (he : Isometry e) (hℓ : 0 ≤ ℓ) (hsmall : ℓ ≤ R) (hD : D = 32 * R)
    (hρ : LipschitzWith 1 ρ)
    (hstart : ρ (e (-D)) - ρ (e 0) ≤ D / 10)
    (hd : ∀ s ∈ Icc (-ℓ) 0, 9 / 10 * (s + D) ≤ d (e (-D)) (e s))
    (hz : z ∈ records e u a D ℓ) :
    6 * R ≤ d (e (-D)) z + ρ z - ρ (e (-D)) ∧
      ∀ x ∈ uIcc (e (-D)) z, a * |z - x| + u x - u z ≤ 0 := by
  obtain ⟨s, hs, rfl, hsuf⟩ := record_suffix hz
  constructor
  · have hr := hρ.dist_le_mul (e 0) (e s)
    rw [he.dist_eq, Real.dist_eq, Real.dist_eq, zero_sub, abs_neg,
      abs_of_nonpos hs.2, NNReal.coe_one, one_mul] at hr
    linarith only [hstart, hd s hs, hs.1, (le_abs_self _).trans hr, hsmall, hℓ, hD]
  · intro x hx
    have hds : -D ≤ s := by linarith only [hD, hsmall, hℓ, hs.1]
    obtain ⟨y, hy, rfl⟩ := intermediate_value_uIcc he.continuous.continuousOn hx
    rw [uIcc_of_le hds] at hy
    rw [← Real.dist_eq, he.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.2)]
    exact hsuf y hy

variable {X : Type*} [PseudoMetricSpace X] {Q : ℝ → X} {o : X}
  {V C : Set X} {L R : ℝ}

/-- Positions passing (6) and the padding test for one fixed part `C` of
the vertex set `V`. The probe `u` has already been pulled back along `Q`.
Both orientations of the subwalk are allowed. -/
def recordEvent (Q : ℝ → X) (o : X) (V C : Set X) (u : ℝ → ℝ)
    (a R ℓ L : ℝ) : Set ℝ :=
  {z ∈ Icc 0 L | (∀ v ∈ V, dist v (Q z) ≤ ℓ → v ∈ C) ∧
    ∃ z' ∈ Icc 0 L, 6 * R ≤ dist (Q z') (Q z) + dist o (Q z) - dist o (Q z') ∧
      ∀ x ∈ uIcc z' z, a * |z - x| + u x - u z ≤ 0}

/-- In an oriented, fitted window satisfying (8), the contacts really
belong to the record event. The padding transfers from the center by the
triangle inequality, and (6) uses the same starting position for all contacts.
As for the affine estimates, the walk is extended by its endpoint values. -/
theorem records_subset_event (he : Isometry e) (ht : e 0 = t)
    (hℓ : 0 ≤ ℓ) (hsmall : ℓ ≤ R) (hD : D = 32 * R)
    (hfit : Icc (t - D) (t + D) ⊆ Icc 0 L)
    (hQ : LipschitzWith 1 Q)
    (hgeo : ∀ x ∈ Icc (t - D) (t + D), ∀ y ∈ Icc (t - D) (t + D),
      9 / 10 * dist x y ≤ dist (Q x) (Q y))
    (hstart : dist o (Q (e (-D))) - dist o (Q t) ≤ D / 10)
    (hpad : ∀ v ∈ V, dist v (Q t) ≤ 4 * ℓ → v ∈ C) :
    records e u a D ℓ ⊆ recordEvent Q o V C u a R ℓ L := by
  have hlong : ℓ ≤ D := by linarith
  have hleft : e (-D) ∈ Icc (t - D) (t + D) := by
    rw [← Real.closedBall_eq_Icc, Metric.mem_closedBall, ← ht, he.dist_eq, Real.dist_eq,
      sub_zero, abs_neg, abs_of_nonneg (hℓ.trans hlong)]
  have hshort (s : ℝ) (hs : s ∈ Icc (-ℓ) 0) : e s ∈ Icc (t - D) (t + D) := by
    rw [← Real.closedBall_eq_Icc, Metric.mem_closedBall, ← ht, he.dist_eq,
      Real.dist_eq, sub_zero, abs_of_nonpos hs.2]
    exact (neg_le.mp hs.1).trans hlong
  have hρ : LipschitzWith 1 (fun x => dist o (Q x)) := by
    simpa only [Function.comp_def, one_mul] using (LipschitzWith.dist_right o).comp hQ
  have hd (s : ℝ) (hs : s ∈ Icc (-ℓ) 0) :
      9 / 10 * (s + D) ≤ dist (Q (e (-D))) (Q (e s)) := by
    have h := hgeo _ hleft _ (hshort s hs)
    rw [he.dist_eq, dist_comm, Real.dist_eq, sub_neg_eq_add,
      abs_of_nonneg (by linarith only [hs.1, hlong] : 0 ≤ s + D)] at h
    exact h
  intro z hz
  have hz' := records_subset he ht hz
  have hsub : Icc (t - ℓ) (t + ℓ) ⊆ Icc (t - D) (t + D) :=
    Icc_subset_Icc (sub_le_sub_left hlong _) (add_le_add_right hlong _)
  refine ⟨hfit (hsub hz'), ?_, e (-D), hfit hleft, ?_⟩
  · intro v hv hdist
    rw [← Real.closedBall_eq_Icc, Metric.mem_closedBall] at hz'
    have hstep : dist (Q z) (Q t) ≤ ℓ := by simpa using hQ.dist_le_mul_of_le hz'
    exact hpad v hv ((dist_triangle _ (Q z) _).trans (by linarith only [hdist, hstep, hℓ]))
  · rw [← ht] at hstart
    exact record_witness (d := fun x y => dist (Q x) (Q y)) he hℓ hsmall hD hρ hstart hd hz

/-- A probability counting the record events for all outcomes dominates
the record mass coming from any subset of successful outcomes. The event
`E i` can include the union over all parts of outcome `i`. -/
theorem recordMass_le_event_probability {T : Finset Ω} {E : Ω → Set ℝ}
    (hS : S ⊆ T) (hp : ∀ i ∈ T, 0 ≤ p i)
    (hsub : ∀ i ∈ S, records e (U i) a D ℓ ⊆ E i) (x : ℝ) :
    recordMass S p e U a D ℓ x ≤ ∑ i ∈ T, (E i).indicator (fun _ => p i) x := by
  have hnonneg (i) (hi : i ∈ T) : 0 ≤ (E i).indicator (fun _ => p i) x :=
    indicator_nonneg (fun _ _ => hp i hi) x
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hS (fun i hi _ => hnonneg i hi))
  refine Finset.sum_le_sum fun i hi => ?_
  by_cases h : x ∈ records e (U i) a D ℓ
  · rw [indicator_of_mem h, indicator_of_mem (hsub i hi h)]
  · rw [indicator_of_notMem h]
    exact hnonneg i (hS hi)

/-- The suffix test is closed in both endpoints. Clamp every fixed test
time to the moving interval, so each resulting inequality is continuous
in the two endpoints. This also works at a degenerate interval. -/
private theorem closed_suffix (hu : Continuous u) :
    IsClosed {z : ℝ × ℝ | ∀ x ∈ uIcc z.2 z.1, a * |z.1 - x| + u x - u z.1 ≤ 0} := by
  let clip := fun (x : ℝ) (z : ℝ × ℝ) => max (min z.2 z.1) (min x (max z.2 z.1))
  have hmem (x : ℝ) (z : ℝ × ℝ) : clip x z ∈ uIcc z.2 z.1 :=
    ⟨le_max_left _ _, max_le ((min_le_left _ _).trans (le_max_left _ _)) (min_le_right _ _)⟩
  have hfix (x : ℝ) (z : ℝ × ℝ) (hx : x ∈ uIcc z.2 z.1) : clip x z = x := by
    change min z.2 z.1 ≤ x ∧ x ≤ max z.2 z.1 at hx
    rw [show clip x z = max (min z.2 z.1) (min x (max z.2 z.1)) from rfl,
      min_eq_left hx.2, max_eq_right hx.1]
  have heq : {z : ℝ × ℝ | ∀ x ∈ uIcc z.2 z.1, a * |z.1 - x| + u x - u z.1 ≤ 0} =
      ⋂ x : ℝ, {z | a * |z.1 - clip x z| + u (clip x z) - u z.1 ≤ 0} := by
    ext z
    rw [mem_iInter]
    refine ⟨fun h x => h _ (hmem x z), fun h x hx => ?_⟩
    simpa only [mem_ofPred_eq, hfix x z hx] using h x
  rw [heq]
  apply isClosed_iInter
  intro x
  have hc : Continuous (clip x) := (continuous_snd.min continuous_fst).max
    (continuous_const.min (continuous_snd.max continuous_fst))
  exact isClosed_le (((continuous_const.mul (continuous_fst.sub hc).abs).add
    (hu.comp hc)).sub (hu.comp continuous_fst)) continuous_const

/-- For a finite subdivision, the full event is Borel. The two conditions
in (6) cut out a compact set of endpoint pairs. Project onto the last point
and intersect with the open set where every vertex outside the part is
farther than the padding radius. -/
theorem measurableSet_recordEvent (hV : V.Finite) (hQ : Continuous Q) (hu : Continuous u) :
    MeasurableSet (recordEvent Q o V C u a R ℓ L) := by
  let pairs := ((Icc 0 L ×ˢ Icc 0 L) ∩ {z : ℝ × ℝ |
    6 * R ≤ dist (Q z.2) (Q z.1) + dist o (Q z.1) - dist o (Q z.2)}) ∩
    {z : ℝ × ℝ | ∀ x ∈ uIcc z.2 z.1, a * |z.1 - x| + u x - u z.1 ≤ 0}
  have hK : IsCompact pairs := by
    refine ((isCompact_Icc.prod isCompact_Icc).inter_right ?_).inter_right (closed_suffix hu)
    have h₁ : Continuous (fun z : ℝ × ℝ => Q z.1) := hQ.comp continuous_fst
    have h₂ : Continuous (fun z : ℝ × ℝ => Q z.2) := hQ.comp continuous_snd
    exact isClosed_le continuous_const (((h₂.dist h₁).add
      (continuous_const.dist h₁)).sub (continuous_const.dist h₂))
  let pad := ⋂ v ∈ V \ C, {z | ℓ < dist v (Q z)}
  have ho : IsOpen pad := hV.sdiff.isOpen_biInter fun v _ =>
    isOpen_lt continuous_const (continuous_const.dist hQ)
  have heq : recordEvent Q o V C u a R ℓ L = (Prod.fst '' pairs) ∩ pad := by
    ext z
    constructor
    · rintro ⟨hz, hp, y, hy, hd, hs⟩
      exact ⟨⟨(z, y), ⟨⟨⟨hz, hy⟩, hd⟩, hs⟩, rfl⟩, mem_iInter₂.mpr fun v hv =>
        lt_of_not_ge fun h => hv.2 (hp v hv.1 h)⟩
    · rintro ⟨⟨⟨z, y⟩, ⟨⟨⟨hz, hy⟩, hd⟩, hs⟩, rfl⟩, hp⟩
      refine ⟨hz, fun v hv h => ?_, y, hy, hd, hs⟩
      by_contra hn
      exact (show ℓ < dist v (Q z) from mem_iInter₂.mp hp v ⟨hv, hn⟩).not_ge h
  rw [heq]
  exact (hK.image continuous_fst).measurableSet.inter ho.measurableSet

/-- The local estimate for a fitted, nearly minimizing window. Each
successful outcome chooses one padded part `parts i` and a probe with
rise (11). Its record event may be included in a larger event `E i`,
for example the union over all parts in that outcome. Thus the receiving
probability `P` can be fixed independently of the choice of center,
orientation and successful outcomes. -/
theorem window_of_successful_probes {T : Finset Ω} {parts : Ω → Set X}
    {E : Ω → Set ℝ} {P : ℝ → ℝ} {d : ℝ}
    (he : Isometry e) (ht : e 0 = t) (ha : 0 < a) (hℓ : 0 < ℓ) (hsmall : ℓ ≤ R)
    (hD : D = 32 * R) (hfit : Icc (t - D) (t + D) ⊆ Icc 0 L)
    (hQ : LipschitzWith 1 Q)
    (hgeo : ∀ x ∈ Icc (t - D) (t + D), ∀ y ∈ Icc (t - D) (t + D),
      9 / 10 * dist x y ≤ dist (Q x) (Q y))
    (hstart : dist o (Q (e (-D))) - dist o (Q t) ≤ D / 10)
    (hS : S ⊆ T) (hp : ∀ i ∈ T, 0 ≤ p i) (hq : 0 < q) (hsuccess : q ≤ ∑ i ∈ S, p i)
    (hpad : ∀ i ∈ S, ∀ v ∈ V, dist v (Q t) ≤ 4 * ℓ → v ∈ parts i)
    (hu : ∀ i ∈ S, LipschitzOnWith 1 (U i ∘ e) (Icc (-ℓ) 0))
    (hrise : ∀ i ∈ S, ∀ v ∈ Icc ℓ D, a * v ≤ U i (e 0) - U i (e (-v)) - a * v)
    (hevent : ∀ i ∈ S, recordEvent Q o V (parts i) (U i) a R ℓ L ⊆ E i)
    (hprob : ∀ x, (∑ i ∈ T, (E i).indicator (fun _ => p i) x) ≤ P x)
    (hlo : d / 2 < w t) (hhi : w t ≤ d)
    (hnear : ∀ x ∈ Icc (t - ℓ) (t + ℓ), |w x - w t| ≤ w t / 10)
    (hG : Integrable (fun x => if 1 / 4 * d ≤ w x ∧ w x ≤ 2 * d then w x * P x else 0)) :
    w t ≤ 1 / (a * q * (9/10)) * ((1 / ℓ) * ∫ x in Icc (t - ℓ) (t + ℓ),
      if 1 / 4 * d ≤ w x ∧ w x ≤ 2 * d then w x * P x else 0) := by
  have hsub (i) (hi : i ∈ S) : records e (U i) a D ℓ ⊆ E i :=
    (records_subset_event he ht hℓ.le hsmall hD hfit hQ hgeo hstart
      (hpad i hi)).trans (hevent i hi)
  exact weighted_window_band he ht ha hℓ (by linarith) (fun i hi => hp i (hS hi)) hq
    hsuccess hu hrise hlo hhi hnear
    (fun x _ => (recordMass_le_event_probability hS hp hsub x).trans (hprob x)) hG

#print axioms isCompact_contacts
#print axioms levels_subset_image_contacts
#print axioms lipschitzOnWith_contacts
#print axioms contact_length
#print axioms isCompact_records
#print axioms records_subset
#print axioms record_suffix
#print axioms records_length
#print axioms weighted_records_integral
#print axioms weighted_window
#print axioms weighted_window_band
#print axioms record_witness
#print axioms records_subset_event
#print axioms recordMass_le_event_probability
#print axioms measurableSet_recordEvent
#print axioms window_of_successful_probes

end GNRS.RecordContact
