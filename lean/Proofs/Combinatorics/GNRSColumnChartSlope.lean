import Proofs.Combinatorics.GNRSColumnChartPaths
import Proofs.Combinatorics.GNRSColumnChartVertical

/-!
# The transient slope on closed balls

Local comparisons within one old identifier hold on vertical intervals
and agree at switches. Sum along an actual shortest route so that every
point visited stays inside the prescribed closed ball. In particular no
assumption about nearby points *outside* the ball, including chart seams,
is needed. This proves the first bound in Appendix A of the article.
-/

noncomputable section
namespace GNRS.Column.Root.Links
open MeasureTheory Set SimpleGraph

variable {V I Ω : Type*} [Fintype V] [MeasurableSpace Ω] {μ : Measure Ω}
  {J : SimpleGraph V} {l : V → V → ℝ} {o : V} {R : Root J l o} {D : R.Links}
  {F G : Frame (R.Index × ℝ) I μ} {P : R.Index × ℝ → ℝ}

/-- Only segments wholly in one old identifier and switches between
its representatives need to be checked. -/
structure Pieces (D : R.Links) (F : Frame (R.Index × ℝ) I μ)
    (P : R.Index × ℝ → ℝ) : Prop where
  /-- On a vertical interval the old orientation is common, even when
  the winning formulas have different names. -/
  line : ∀ i a b c, (∀ t ∈ uIcc a b, F.name (i,t) = c) →
    Vertical (uIcc a b) (fun t => P (i,t))
  /-- The clamped formulas agree across switching identifications. -/
  switch : ∀ i j t, D.Switch i j t → F.name (i,t) = F.name (j,t) → P (i,t) = P (j,t)

namespace Pieces

/-- The sum of vertical variations is bounded along any route for
which the initial distance from the center plus the travel fits in
the ball. Allowing a nonzero initial distance is needed for induction. -/
theorem along (h : Pieces D F P) {v : R.Index × ℝ} {r : ℝ}
    (same : F.common D.metric v r) {i j : R.Index} {a b u : ℝ}
    (path : D.Route i a j b u) (fits : D.metric v (i,a) + u ≤ r) :
    |P (j,b) - P (i,a)| ≤ u / 10000 := by
  induction path with
  | line i a b =>
    have cover (t : ℝ) (ht : t ∈ uIcc a b) : F.name (i,t) = F.name v := by
      apply same
      have ht' : |t - a| ≤ |b - a| := by
        rcases mem_uIcc.mp ht with ⟨hl, hu⟩ | ⟨hl, hu⟩
        · rw [abs_of_nonneg (sub_nonneg.mpr hl), abs_of_nonneg (sub_nonneg.mpr (hl.trans hu))]
          linarith
        · rw [abs_of_nonpos (sub_nonpos.mpr hu), abs_of_nonpos (sub_nonpos.mpr (hl.trans hu))]
          linarith
      have tr := D.metric_triangle v (i,a) (i,t)
      rw [D.line_metric] at tr
      linarith
    exact h.line i a b _ cover b right_mem_uIcc a left_mem_uIcc
  | @switch i j a sw =>
    have tr := D.metric_triangle v (i,a) (j,a)
    rw [D.switch_metric sw] at tr
    have eq := (same (i,a) (by linarith)).trans (same (j,a) (by linarith)).symm
    rw [h.switch i j a sw eq, sub_self, abs_zero, zero_div]
  | @chain i a j b k c u w p q ih ih' =>
    have hw := (abs_nonneg _).trans (D.height_bound q)
    have hh := ih (by linarith)
    have hu : D.metric (i,a) (j,b) ≤ u := D.metric_le p
    have hh' := ih' (by linarith only [fits, hu, D.metric_triangle v (i,a) (j,b)])
    exact (abs_sub_le _ (P (j,b)) _).trans (by linarith only [hh, hh'])

/-- Choosing a shortest route, including at zero distance, gives the
transient estimate in the old variables. -/
theorem slope (h : Pieces D F P) (x y : R.Index × ℝ)
    (same : F.common D.metric x (D.metric x y)) :
    |P y - P x| ≤ D.metric x y / 10000 :=
  h.along same (D.shortest x y) (by simp [D.metric_self])

/-- The local per-point movements, recordings and vertical pieces
suffice to construct one of the chronological updates in a schedule. -/
theorem update (h : Pieces D F P) {s : ℝ} (hs : 0 < s)
    (moves : ∀ v, LocalMove D.metric s F G P v)
    (records : ∀ v, Recording Prod.snd F G P v) :
    Update D.metric Prod.snd s F G P :=
  Update.ofLocal hs D.metric_triangle moves records (fun x v _ => h.slope x v)

#print axioms along
#print axioms slope
#print axioms update

end Pieces
end GNRS.Column.Root.Links
