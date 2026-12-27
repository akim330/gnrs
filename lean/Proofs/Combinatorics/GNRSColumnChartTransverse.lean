import Proofs.Combinatorics.GNRSColumnBand
import Proofs.Combinatorics.GNRSColumnChartOrdered
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Transverse distance of a chart

The pinned `ordered.tex`, lines 133–178, assigns opposite signs to
the two open arcs of columns. We use `none` on the two boundary columns.
The Lipschitz estimate only uses the slope of the original field and its
switch identities, so it applies to any such assignment of sides.
-/

noncomputable section
namespace GNRS.Column.Root.Links
open SimpleGraph Metric

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Links}

/-- The data fixed for the lifetime of one ordered identifier. -/
structure Transverse (D : R.Links) (I : Set ℝ) where
  side : R.Index → Option Bool
  field : R.Index → ℝ → ℝ
  slope : ∀ i s t, s ∈ I → t ∈ I → |field i s - field i t| ≤ 4 * |s - t|
  agree : ∀ i j t, t ∈ I → D.Switch i j t → field i t = field j t

namespace Transverse
variable {I : Set ℝ} (T : Transverse D I) {i j : R.Index} {s t r : ℝ}

/-- The product metric on ℝ × ℝ is the maximum metric. Including the
second copy at a switch incident to a boundary adds no new point, since
the two field values there agree. -/
def zeroSet : Set (ℝ × ℝ) :=
  {p | ∃ i t, t ∈ I ∧ p = (T.field i t, t) ∧
    (T.side i = none ∨ ∃ j, D.Switch i j t ∧ T.side i ≠ T.side j)}

/-- Signed transverse distance, zero on either boundary. -/
def value (i : R.Index) (t : ℝ) : ℝ :=
  match T.side i with
  | none => 0
  | some σ => withSign σ (infDist (T.field i t, t) T.zeroSet)

/-- The height graph of the field has slope at most four. Composing
with Mathlib's distance to a set preserves that bound. -/
lemma vertical (i : R.Index) (hs : s ∈ I) (ht : t ∈ I) :
    |T.value i s - T.value i t| ≤ 4 * |s - t| := by
  have h := (lipschitz_infDist_pt T.zeroSet).dist_le_mul (T.field i s,s) (T.field i t,t)
  simp only [Real.dist_eq, Prod.dist_eq, NNReal.coe_one, one_mul] at h
  have bound := h.trans (max_le (T.slope i s t hs ht) (by linarith [abs_nonneg (s-t)]))
  unfold value
  cases T.side i with
  | none => simp
  | some σ =>
    cases σ
    · simpa [withSign, neg_add_eq_sub, abs_sub_comm] using bound
    · exact bound

/-- A side change at a switch forces zero transverse distance. -/
lemma switch (ht : t ∈ I) (e : D.Switch i j t) : T.value i t = T.value j t := by
  have h := T.agree i j t ht e
  by_cases same : T.side i = T.side j
  · rw [value, value, h, same]
  have hz : (T.field i t,t) ∈ T.zeroSet := ⟨i,t,ht,rfl,.inr ⟨j,e,same⟩⟩
  rw [value, value, ← h, infDist_zero_of_mem hz]
  cases T.side i <;> cases T.side j <;> simp [withSign]

/-- The same constant applies along paths in the band. -/
theorem travel {a : R.Index} {u : ℝ} (p : D.Travel I a u i t r) :
    t ∈ I ∧ |T.value i t - T.value a u| ≤ 4 * r := by
  induction p with
  | start h => exact ⟨h, by simp⟩
  | @vertical i s t r _ ht ih =>
    exact ⟨ht, (abs_sub_le _ (T.value i s) _).trans
      (by linarith only [T.vertical i ht ih.1, ih.2])⟩
  | cross _ e ih => rw [← T.switch ih.1 e]; exact ih

#print axioms vertical
#print axioms switch
#print axioms travel
end Transverse
end GNRS.Column.Root.Links
