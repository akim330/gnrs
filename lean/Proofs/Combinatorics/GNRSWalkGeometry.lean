import Proofs.Combinatorics.GNRSWalkEstimate
import Proofs.Combinatorics.GNRSWindowSlope
import Proofs.Combinatorics.GNRSProbeRise
import Proofs.Combinatorics.GNRSRecordContact

/-!
# From the probe experiment to the GNRS walk estimate

For a table along a metric-space walk, (8) and the successful outcomes of
the two-partition experiment imply the single-bin estimate used in
`GNRSWalkEstimate`. The local hypotheses here require no running maximum,
tilt inequality, or average lower bound.

For each center, the outer radial slope chooses which half to use. The
height sign is then chosen to give nonnegative slope on that half.
The signed height, part and cone determine the whole tilted function.
They must be sampled with the probability bounds in `Experiments`.
-/

noncomputable section
namespace GNRS.Windows

open MeasureTheory Finset AffineEnergy RecordBlocks ProbeRise RecordContact

variable {X : Type*} [PseudoMetricSpace X] {Q : ℝ → X} {o : X}
  {h : X → ℝ} {F G e : ℝ → ℝ} {γ L t r D a ε C₀ q : ℝ}

/-- Centered linear approximation with an error floor at the last radius. -/
def Fits (F : ℝ → ℝ) (t c γ D r : ℝ) : Prop :=
  ∀ v : ℝ, |v| ≤ D → |F (t + v) - F t - c * v| ≤ 20 * γ * max |v| r

/-- Orient the arclength line once for both functions, using the radial
slope. The second slope changes sign if we read the interval backwards. -/
private theorem orient {c d : ℝ}
    (hf : Fits F t c γ D r) (hg : Fits G t d γ D r) (hr : 0 ≤ r) (hrD : r ≤ D)
    (hγ : 40 * γ ≤ 1 / 100) :
    ∃ e : ℝ → ℝ, Isometry e ∧ e 0 = t ∧ G (e (-D)) - G t ≤ D / 10 ∧
      ∃ b : ℝ, ∀ v ∈ Set.Icc (-D) 0,
        |F (e v) - F t - b * v| ≤ 20 * γ * max |v| r := by
  have hD := hr.trans hrD
  have small : 20 * γ * D ≤ D / 10 := by
    linarith only [hD, mul_le_mul_of_nonneg_right hγ hD]
  rcases le_total 0 d with h|h
  · refine ⟨fun s => t + s, Isometry.of_dist_eq ?_, add_zero t, ?_, c, ?_⟩
    · intro x y
      rw [Real.dist_eq, Real.dist_eq, add_sub_add_left_eq_sub]
    · have h' := (abs_le.mp (hg (-D) (by simp [abs_of_nonneg hD]))).2
      rw [abs_neg, abs_of_nonneg hD, max_eq_left hrD] at h'
      linarith only [h', small, mul_nonneg h hD]
    · intro v hv
      exact hf v (abs_le.mpr ⟨hv.1, hv.2.trans hD⟩)
  · refine ⟨fun s => t - s, Isometry.of_dist_eq ?_, sub_zero t, ?_, -c, ?_⟩
    · intro x y
      rw [Real.dist_eq, Real.dist_eq, show t - x - (t - y) = -(x - y) by ring, abs_neg]
    · have h' := (abs_le.mp (hg D (by simp [abs_of_nonneg hD]))).2
      rw [abs_of_nonneg hD, max_eq_left hrD] at h'
      simp only [sub_neg_eq_add]
      linarith only [h', small, mul_nonpos_of_nonpos_of_nonneg h hD]
    · intro v hv
      have h' := hf (-v) (by rw [abs_neg]; exact abs_le.mpr ⟨hv.1, hv.2.trans hD⟩)
      simpa only [← sub_eq_add_neg, mul_neg, neg_mul, abs_neg] using h'

/-- The height sign is chosen after orienting the line. These choices
depend only on the two deterministic functions on the fitted window. -/
private lemma sign_height {c : ℝ} (ht : e 0 = t)
    (hh : LipschitzWith 1 h)
    (hc : ∀ v ∈ Set.Icc (-D) 0,
      |h (Q (e v)) - h (Q t) - c * v| ≤ 20 * γ * max |v| r) :
    ∃ H : X → ℝ, (H = h ∨ H = -h) ∧ LipschitzWith 1 H ∧ ∃ b : ℝ, 0 ≤ b ∧
      ∀ v ∈ Set.Icc (-D) 0,
        |H (Q (e v)) - H (Q (e 0)) - b * v| ≤ 20 * γ * max |v| r := by
  rcases le_total 0 c with pos | neg
  · exact ⟨h, Or.inl rfl, hh, c, pos, by rw [ht]; exact hc⟩
  refine ⟨-h, Or.inr rfl, ?_, -c, neg_nonneg.mpr neg, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Pi.neg_apply, dist_neg_neg] using hh.dist_le_mul x y
  · intro v hv
    simp only [Pi.neg_apply, ht]
    rw [show -h (Q (e v)) - -h (Q t) - -c * v =
      -(h (Q (e v)) - h (Q t) - c * v) by ring, abs_neg]
    exact hc v hv

private lemma oriented_window {R : ℝ} (he : Isometry e) (ht : e 0 = t)
    (hQ : LipschitzWith 1 Q)
    (hgeo : ∀ x ∈ Set.Icc (t-32*R) (t+32*R), ∀ y ∈ Set.Icc (t-32*R) (t+32*R),
      9 / 10 * dist x y ≤ dist (Q x) (Q y)) :
    Window (Q ∘ e) R := by
  have range (s : ℝ) (hs : s ∈ Set.Icc (-(32 * R)) 0) :
      e s ∈ Set.Icc (t-32*R) (t+32*R) := by
    rw [← Real.closedBall_eq_Icc, Metric.mem_closedBall, ← ht, he.dist_eq, Real.dist_eq,
      sub_zero, abs_of_nonpos hs.2]
    exact neg_le.mp hs.1
  constructor
  · simpa using (hQ.comp he.lipschitzWith).lipschitzOnWith
      (s := Set.Icc (-(32 * R)) 0)
  · intro x hx y hy
    have hg := hgeo _ (range x hx) _ (range y hy)
    rw [he.dist_eq, Real.dist_eq] at hg
    exact hg

/-- The successful outcomes of the finite experiment for this orientation
and height sign. Only one coarse part is used for each outcome. Its event
contributes to the probability of the union of the events over parts. -/
structure Batch (Ω : Type*) (Q : ℝ → X) (o : X) (V : Set X) (e : ℝ → ℝ)
    (H : X → ℝ) (P : ℝ → ℝ) (L a ε C₀ r R q : ℝ) where
  chosen : Finset Ω
  mass : Ω → ℝ
  cone : Ω → X → ℝ
  part : Ω → Set X
  nonneg : ∀ i ∈ chosen, 0 ≤ mass i
  success : q ≤ ∑ i ∈ chosen, mass i
  lip : ∀ i ∈ chosen, LipschitzWith 1 (cone i)
  event : ∀ i ∈ chosen, Event (Q ∘ e) V (part i) (cone i) ε C₀ r R
  counted : ∀ x, (∑ i ∈ chosen, (recordEvent Q o V (part i)
    (tiltedHeight H (cone i) (part i) ∘ Q) a R r L).indicator (fun _ => mass i) x) ≤ P x

variable {Ω : Type*} {V : Set X} {P w : ℝ → ℝ} {H : X → ℝ} {R d : ℝ}

set_option maxHeartbeats 600000 in
/-- Combine the affine estimate, rise of the perturbed height, and
the first hits of tilted levels to obtain (12) for a fixed bin. -/
theorem batch_estimate (B : Batch Ω Q o V e H P L a ε C₀ r R q)
    (hparam : Parameters a γ ε C₀ r R) (ha : 0 < a) (hq : 0 < q) (hr : 0 < r)
    (he : Isometry e) (ht : e 0 = t) (hh : LipschitzWith 1 H)
    (hfit : Set.Icc (t - 32*R) (t + 32*R) ⊆ Set.Icc 0 L)
    (hQ : LipschitzWith 1 Q)
    (hgeo : ∀ x ∈ Set.Icc (t-32*R) (t+32*R), ∀ y ∈ Set.Icc (t-32*R) (t+32*R),
      9 / 10 * dist x y ≤ dist (Q x) (Q y))
    (hstart : dist o (Q (e (-(32 * R)))) - dist o (Q t) ≤ 32 * R / 10)
    {c : ℝ} (hc : 0 ≤ c) (happrox : ∀ v ∈ Set.Icc (-(32*R)) 0,
      |H (Q (e v)) - H (Q (e 0)) - c * v| ≤ 20 * γ * max |v| r)
    (hlo : d / 2 < w t) (hhi : w t ≤ d)
    (hnear : ∀ x ∈ Set.Icc (t - r) (t + r), |w x - w t| ≤ w t / 10)
    (hG : Integrable (fun x => if 1 / 4 * d ≤ w x ∧ w x ≤ 2 * d then w x * P x else 0)) :
    w t ≤ 1 / (a * q * (9/10)) *
      average (fun x => if 1 / 4 * d ≤ w x ∧ w x ≤ 2 * d then w x * P x else 0) r t := by
  let U := fun i => tiltedHeight H (B.cone i) (B.part i) ∘ Q
  have hw := oriented_window he ht hQ hgeo
  refine window_of_successful_probes (U := U) (parts := B.part)
    (E := fun i => recordEvent Q o V (B.part i) (U i) a R r L)
    (w := w) (P := P) (d := d) (S := B.chosen) (T := B.chosen) (p := B.mass)
    (V := V) (o := o) (R := R) (D := 32 * R)
    he ht ha hr hparam.short_le rfl hfit hQ hgeo hstart
    (Finset.Subset.refl _) B.nonneg hq B.success ?_ ?_ ?_
    (fun _ _ => Set.Subset.rfl) B.counted hlo hhi hnear hG
  · intro i hi v hv hdist
    apply (B.event i hi).padding v hv
    simpa only [Function.comp_apply, ht] using hdist
  · intro i hi
    have hy := (height_contraction hh (B.lip i hi) (B.part i)).comp (hQ.comp he.lipschitzWith)
    simpa only [one_mul, Function.comp_assoc, U] using hy.lipschitzOnWith (s:=Set.Icc (-r) 0)
  · intro i hi v hv
    exact rise (h := H) (P := Q ∘ e) hparam hw (B.event i hi) hc happrox v hv

namespace Table

/-- The experiment is required only for an oriented window satisfying
the distance bound in (8). Its probability is independent of the center,
the weight bin and the choice of sign. -/
structure Experiments (Ω : Type*) (T : Table) (B : Finset ℕ) (Q : ℝ → X)
    (o : X) (V : Set X) (h : X → ℝ) (K : ℕ) (a γ ε C₀ q : ℝ) : Prop where
  parameters : ∀ j ∈ B, ∀ n ∈ T.tests, Parameters a γ ε C₀ (radius K j n) (scale j)
  variation : ∀ j ∈ B, ∀ n ∈ T.tests, ∀ t, 32 * scale j ≤ t → t + 32 * scale j ≤ T.L →
    ∀ x ∈ Set.Icc (t - radius K j n) (t + radius K j n),
      |T.w j x - T.w j t| ≤ decay n / 20
  favorable : ∀ j ∈ B, ∀ n ∈ T.tests, ∀ e : ℝ → ℝ,
    Window (Q ∘ e) (scale j) → ∀ H : X → ℝ, H = h ∨ H = -h →
    Nonempty (Batch Ω Q o V e H (T.p j n) T.L a ε C₀ (radius K j n) (scale j) q)

variable {T : Table} {B : Finset ℕ} {K : ℕ}

/-- Orient and sign each good window separately. The record probabilities
at the receiving positions are fixed before making either choice. -/
theorem localRecords_of_experiments (hQ : LipschitzWith 1 Q) (hh : LipschitzWith 1 h)
    (hf : OnWalk (h ∘ Q) T.L) (hg : OnWalk (fun z => dist o (Q z)) T.L)
    (hgeo : ∀ x ∈ Set.Icc 0 T.L, ∀ y ∈ Set.Icc 0 T.L, dist x y ≤ 64*R →
      9/10 * dist x y ≤ dist (Q x) (Q y))
    (through : ∀ j ∈ B, scale j ≤ R) (piece : Consecutive T.levels B)
    (ha : 0 < a) (hγ : 0 < γ) (hq : 0 < q)
    (ex : T.Experiments Ω B Q o V h K a γ ε C₀ q) :
    T.LocalRecords B (h ∘ Q) (fun z => dist o (Q z)) K γ (1/(a*q*(9/10))) := by
  intro j hj n hn t hl hr lo hi f g
  have par := ex.parameters j hj n hn
  have hs := scale_pos j
  have hshort : radius K j n ≤ 32 * scale j := by linarith only [hs, par.short_le]
  obtain ⟨c, _, fc⟩ := f.exists_slope hf hγ
  obtain ⟨d, _, gd⟩ := g.exists_slope hg hγ
  obtain ⟨e, he, ht, hstart, c', hc'⟩ := orient (F := h ∘ Q) (G := fun z => dist o (Q z))
    (c := c) (d := d) (γ := γ) (r := radius K j n) (D := 32 * scale j) (t := t)
    fc gd (radius_pos _ _ _).le hshort (par.error_small.trans par.tilt_le)
  obtain ⟨H, hH, hL, b, hb, happrox⟩ := sign_height (Q := Q) ht hh hc'
  have fit : Set.Icc (t - 32*scale j) (t + 32*scale j) ⊆ Set.Icc 0 T.L := by
    rintro x ⟨hx, hy⟩
    exact ⟨(sub_nonneg.mpr hl).trans hx, hy.trans hr⟩
  have geo : ∀ x ∈ Set.Icc (t-32*scale j) (t+32*scale j),
      ∀ y ∈ Set.Icc (t-32*scale j) (t+32*scale j),
        9 / 10 * dist x y ≤ dist (Q x) (Q y) := by
    intro x hx y hy
    apply hgeo x (fit hx) y (fit hy)
    rw [Real.dist_eq]
    exact abs_le.mpr ⟨by linarith only [hx.1, hy.2, through j hj],
      by linarith only [hx.2, hy.1, through j hj]⟩
  obtain ⟨batch⟩ := ex.favorable j hj n hn e (oriented_window he ht hQ geo) H hH
  have hlo : decay n / 2 < T.w j t := by
    simpa only [decay, scale, pow_succ, mul_inv, div_eq_mul_inv] using lo
  refine batch_estimate (w := T.w j) batch par ha hq (radius_pos _ _ _) he ht hL
    fit hQ geo hstart hb happrox hlo hi ?_ (T.receive_int (piece.subset hj) hn)
  intro x hx
  exact (ex.variation j hj n hn t hl hr x hx).trans (by linarith only [hlo])

#print axioms batch_estimate
#print axioms localRecords_of_experiments

end Table
end GNRS.Windows
