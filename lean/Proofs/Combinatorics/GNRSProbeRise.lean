import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith

/-!
# Rise of the local probe on an oriented GNRS window

This is the deterministic part of §5 of `Research/GNRSChangingLengths.md`
between the probe event and (11). Write `P s = Q (e s)` for the oriented
curve, where `e s = t + s` or `t - s`. Thus `P 0` is the center and
`P (-v)` is the point a distance `v` back in arclength. The height `h`
already incorporates the sign chosen to make its affine slope nonnegative.

On the near arc, the difference of the cone heights pays for the small
distance from the center to the part. Farther away, the weak diameter
bound for the part and (8) force this distance term to pay for the full
height of any cone. We use Mathlib's `Metric.infDist_le_dist_of_mem` and
`Metric.le_infDist`, exhibiting a member of the part even if the center
is in an edge interior. The estimates do not need finiteness or planarity.
-/

noncomputable section

open Set Metric

namespace GNRS.ProbeRise

variable {X : Type*} [PseudoMetricSpace X]

/-- The probe `f_C` of §2. The set `C` consists of subdivision vertices. -/
def probe (k : X → ℝ) (C : Set X) (z : X) : ℝ :=
  (k z - infDist z C) / 2

/-- The function `u` to which the running maximum argument applies. -/
def tiltedHeight (h k : X → ℝ) (C : Set X) (z : X) : ℝ :=
  (2 * h z + probe k C z) / 3

variable {h k : X → ℝ} {P : ℝ → X} {V C : Set X}
variable {a γ ε C₀ ℓ R v s c : ℝ}

/-- The difference of the two contractions costs at most twice the distance. -/
theorem probe_contraction (hk : LipschitzWith 1 k) (C : Set X) :
    LipschitzWith 1 (probe k C) := by
  apply LipschitzWith.of_le_add
  intro x y
  have hkxy := hk.le_add_mul x y
  simp only [NNReal.coe_one, one_mul] at hkxy
  have hd : infDist y C ≤ infDist x C + dist y x := infDist_le_infDist_add_dist
  rw [dist_comm y x] at hd
  unfold probe
  linarith only [hkxy, hd]

/-- Convex combination preserves the contraction bound needed on the last arc. -/
theorem height_contraction (hh : LipschitzWith 1 h) (hk : LipschitzWith 1 k) (C : Set X) :
    LipschitzWith 1 (tiltedHeight h k C) := by
  apply LipschitzWith.of_le_add
  intro x y
  have hhxy := hh.le_add_mul x y
  have hfxy := (probe_contraction hk C).le_add_mul x y
  simp only [NNReal.coe_one, one_mul] at hhxy hfxy
  unfold tiltedHeight
  linarith only [hhxy, hfxy]

/-- Consequences of the parameter choices in §§1 and 5. Only the weaker
bounds `ℓ ≤ R`, `1 ≤ C₀`, `ε ≤ 1` and non-strict numerical inequalities
are needed here. -/
structure Parameters (a γ ε C₀ ℓ R : ℝ) : Prop where
  short_nonneg : 0 ≤ ℓ
  short_le : ℓ ≤ R
  diameter_ge : 1 ≤ C₀
  eps_nonneg : 0 ≤ ε
  eps_le : ε ≤ 1
  tilt_nonneg : 0 ≤ a
  tilt_le : a ≤ 1 / 100
  tilt_small : 1000 * a * C₀ ≤ ε
  error_small : 40 * γ ≤ a

/-- Arclength contraction and (8) restricted to the chosen half window. -/
structure Window (P : ℝ → X) (R : ℝ) : Prop where
  contraction : LipschitzOnWith 1 P (Icc (-(32 * R)) 0)
  lower : ∀ x ∈ Icc (-(32 * R)) 0, ∀ y ∈ Icc (-(32 * R)) 0,
    9 / 10 * |x - y| ≤ dist (P x) (P y)

/-- The outcome at the center. The cone bound comes from the truncation at
`ℓ/8` in §2. Only one mesh vertex near the center is needed. The near arc
condition is restricted to positions that actually occur on the window. -/
structure Event (P : ℝ → X) (V C : Set X) (k : X → ℝ) (ε C₀ ℓ R : ℝ) : Prop where
  mesh : ∃ w ∈ V, dist (P 0) w ≤ ε * ℓ / 10000
  padding : ∀ w ∈ V, dist w (P 0) ≤ 4 * ℓ → w ∈ C
  diameter : ∀ w ∈ C, ∀ y ∈ C, dist w y ≤ C₀ * ℓ
  cone_bound : ∀ y, k y ≤ ℓ / 8
  high : 9 / 10 * ε * ℓ ≤ k (P 0)
  low : ∀ v ∈ Icc ℓ (32 * R), v ≤ 4 * C₀ * ℓ → k (P (-v)) ≤ ε * ℓ / 4

/-- A vertex close to the center lies in the padded part. In particular
`infDist` below is always taken over a nonempty set. -/
private lemma close_vertex (p : Parameters a γ ε C₀ ℓ R) (E : Event P V C k ε C₀ ℓ R) :
    ∃ w ∈ C, dist (P 0) w ≤ ε * ℓ / 10000 := by
  obtain ⟨w, hw, hd⟩ := E.mesh
  refine ⟨w, E.padding w hw ?_, hd⟩
  rw [dist_comm]
  linarith only [hd, p.short_nonneg, mul_le_mul_of_nonneg_right p.eps_le p.short_nonneg]

/-- The cone event alone gives the rise on the near part of the arc. -/
theorem near_probe (p : Parameters a γ ε C₀ ℓ R) (E : Event P V C k ε C₀ ℓ R)
    (hv : v ∈ Icc ℓ (32 * R)) (hnear : v ≤ 4 * C₀ * ℓ) :
    ε * ℓ / 4 ≤ probe k C (P 0) - probe k C (P (-v)) := by
  obtain ⟨w, hw, hd⟩ := close_vertex p E
  have hq := (infDist_le_dist_of_mem hw).trans hd
  unfold probe
  linarith only [hq, E.high, E.low v hv hnear, mul_nonneg p.eps_nonneg p.short_nonneg,
    show 0 ≤ infDist (P (-v)) C from infDist_nonneg]

/-- Beyond the near arc, (8) separates the point from every member of
`C`. The cone at that point need not be low. -/
theorem far_probe (p : Parameters a γ ε C₀ ℓ R) (W : Window P R)
    (E : Event P V C k ε C₀ ℓ R) (hv : v ∈ Icc ℓ (32 * R)) (hfar : 4 * C₀ * ℓ ≤ v) :
    v / 5 ≤ probe k C (P 0) - probe k C (P (-v)) := by
  obtain ⟨w, hw, hd⟩ := close_vertex p E
  have hv0 := p.short_nonneg.trans hv.1
  have hq := (infDist_le_dist_of_mem hw).trans hd
  have hsep := W.lower 0 ⟨by linarith only [hv0, hv.2], le_rfl⟩
    (-v) ⟨neg_le_neg hv.2, neg_nonpos.mpr hv0⟩
  rw [zero_sub, neg_neg, abs_of_nonneg hv0] at hsep
  -- The same lower bound on distance holds for every y in the part.
  have haway : 9 / 10 * v - ε * ℓ / 10000 - C₀ * ℓ ≤ infDist (P (-v)) C := by
    apply (le_infDist ⟨w, hw⟩).mpr
    intro y hy
    have htri := dist_triangle4 (P 0) w y (P (-v))
    rw [dist_comm y (P (-v))] at htri
    linarith only [hsep, htri, hd, E.diameter w hw y hy]
  unfold probe
  linarith only [haway, hq, E.high, E.cone_bound (P (-v)), hfar,
    mul_nonneg p.eps_nonneg p.short_nonneg,
    mul_le_mul_of_nonneg_right p.eps_le p.short_nonneg,
    mul_le_mul_of_nonneg_right p.diameter_ge p.short_nonneg, p.short_nonneg]

/-- Equation (11) with the signed height. Both probe bounds pay `7 a v`.
The two copies of the height lose at most `a v` by (10), leaving
`6 a v` before the normalization by three. -/
theorem rise (p : Parameters a γ ε C₀ ℓ R) (W : Window P R)
    (E : Event P V C k ε C₀ ℓ R) (hc : 0 ≤ c)
    (hh : ∀ s ∈ Icc (-(32 * R)) 0,
      |h (P s) - h (P 0) - c * s| ≤ 20 * γ * max |s| ℓ) :
    ∀ v ∈ Icc ℓ (32 * R),
      a * v ≤ tiltedHeight h k C (P 0) - tiltedHeight h k C (P (-v)) - a * v := by
  intro v hv
  have hv0 := p.short_nonneg.trans hv.1
  have hf : 7 * a * v ≤ probe k C (P 0) - probe k C (P (-v)) := by
    rcases le_total v (4 * C₀ * ℓ) with near | far
    · refine le_trans ?_ (near_probe p E hv near)
      linarith only [mul_le_mul_of_nonneg_left near p.tilt_nonneg,
        mul_le_mul_of_nonneg_right p.tilt_small p.short_nonneg,
        mul_nonneg p.eps_nonneg p.short_nonneg]
    · refine le_trans ?_ (far_probe p W E hv far)
      linarith only [mul_le_mul_of_nonneg_right p.tilt_le hv0, hv0]
  -- A nonnegative slope cannot increase the past height relative to the center.
  have herr := (abs_le.mp (hh (-v) ⟨neg_le_neg hv.2, neg_nonpos.mpr hv0⟩)).2
  rw [abs_neg, abs_of_nonneg hv0, max_eq_left hv.1] at herr
  unfold tiltedHeight
  linarith only [hf, herr, mul_nonneg hc hv0, mul_le_mul_of_nonneg_right p.error_small hv0]

/-- On the last segment, the distance from the center is at most `ℓ`. -/
private lemma last_dist (p : Parameters a γ ε C₀ ℓ R) (W : Window P R)
    (hs : s ∈ Icc (-ℓ) 0) : dist (P s) (P 0) ≤ ℓ := by
  have hd := W.contraction.dist_le_mul s
    ⟨by linarith only [p.short_nonneg, p.short_le, hs.1], hs.2⟩ 0
    ⟨by linarith only [p.short_nonneg, p.short_le], le_rfl⟩
  rw [NNReal.coe_one, one_mul, Real.dist_eq, sub_zero, abs_of_nonpos hs.2] at hd
  linarith only [hd, hs.1]

/-- The very same part pads each position on the final segment, as required
in §4 before (6). This does not require the position to be a record. -/
theorem padded (p : Parameters a γ ε C₀ ℓ R) (W : Window P R)
    (E : Event P V C k ε C₀ ℓ R) (hs : s ∈ Icc (-ℓ) 0) :
    ∀ w ∈ V, dist w (P s) ≤ ℓ → w ∈ C := by
  intro w hw hd
  apply E.padding w hw
  linarith only [dist_triangle w (P s) (P 0), last_dist p W hs, hd, p.short_nonneg]

/-- The first line of (6) holds for the common start and *every* final
position. The orientation of the root-distance slope controls the root
distance at the start via (10). A triangle inequality then suffices to
compare the center with the tested position. -/
theorem exterior (p : Parameters a γ ε C₀ ℓ R) (W : Window P R)
    (o : X) (hc : 0 ≤ c)
    (hr : ∀ s ∈ Icc (-(32 * R)) 0,
      |dist o (P s) - dist o (P 0) - c * s| ≤ 20 * γ * max |s| ℓ)
    (hs : s ∈ Icc (-ℓ) 0) :
    6 * R ≤ dist (P (-(32 * R))) (P s) + dist o (P s) - dist o (P (-(32 * R))) := by
  have hR := p.short_nonneg.trans p.short_le
  have hD : ℓ ≤ 32 * R := by linarith only [p.short_le, hR]
  have hD0 := p.short_nonneg.trans hD
  have hstart : -(32 * R) ∈ Icc (-(32 * R)) 0 := ⟨le_rfl, neg_nonpos.mpr hD0⟩
  have herr := (abs_le.mp (hr _ hstart)).2
  rw [abs_neg, abs_of_nonneg hD0, max_eq_left hD] at herr
  have hsep := W.lower _ hstart s ⟨(neg_le_neg hD).trans hs.1, hs.2⟩
  rw [abs_of_nonpos (sub_nonpos.mpr ((neg_le_neg hD).trans hs.1))] at hsep
  have hroot := dist_triangle o (P s) (P 0)
  have he := mul_le_mul_of_nonneg_right (p.error_small.trans p.tilt_le) hR
  linarith only [herr, hsep, hroot, he, mul_nonneg hc hD0, last_dist p W hs,
    hs.1, p.short_le, hR]

#print axioms probe_contraction
#print axioms height_contraction
#print axioms near_probe
#print axioms far_probe
#print axioms rise
#print axioms padded
#print axioms exterior

end GNRS.ProbeRise
