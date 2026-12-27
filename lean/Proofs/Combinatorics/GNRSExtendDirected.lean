import Proofs.Combinatorics.GNRSExtendSweep
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Directed extension from ordered terminal laws

This is the extension argument of `lem:extend` in
`Papers/gnrs-article.tex`. The extension uses only order at slope
one quarter, a terminal lower bound, and a variation bound. The
final theorem obtains these properties by restriction from a graph
satisfying the bounded-treewidth law `thm:width`. Establishing that
law for a given treewidth bound is a separate input.
-/

noncomputable section
open scoped Classical
namespace GNRS.Extend
open Assembly Problem SimpleGraph

variable {V W : Type*} [MetricSpace V] {Z : Set V} {h : V → ℝ}
  {B c U : ℝ}

/-- Extend an ordered terminal law with variation constant `U`.
Multiplying the preliminary law by the reciprocal of `512 * U`
pays for the correction to the exact prescribed height. -/
theorem directed [Fintype V] (hz : Z.Nonempty) (hh : ∀ x y, |h x - h y| ≤ dist x y)
    (hu : 0 < U) {L : Law Z}
    (H : Ordered L (fun x y : Z => dist (x : V) (y : V)) (fun x : Z => h x) (1/4) c U) :
    Ambient dist Z h (c / (512 * U)) := by
  obtain ⟨M, hm, hd⟩ := H.swept hh hz
  have hp : 0 < 512 * U := mul_pos (by norm_num) hu
  let N := M.scale (512 * U)⁻¹ (inv_pos.mpr hp).le
  have hn (x y : V) : 2 * N.dropMass x y ≤ dist x y + h x - h y := by
    unfold N
    rw [Law.drop_scale, mul_left_comm, inv_mul_le_iff₀ hp]
    change 2 * M.dropMass x y ≤ 512 * U * slack h x y
    linarith only [hd x y]
  obtain ⟨A, ha, he⟩ := N.correct_dominated h dist dist_comm hn
  refine ⟨A, ha, fun x y => (he x y).2, ?_⟩
  intro x hx y hy
  apply le_trans _ (he x y).1
  unfold N
  rw [Law.scale_cost]
  change c / (512 * U) * dist x y ≤ (512 * U)⁻¹ * M.cost (⟨x, hx⟩ : Z) (⟨y, hy⟩ : Z)
  rw [hm, div_eq_inv_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (H.lower ⟨x, hx⟩ ⟨y, hy⟩) (inv_pos.mpr hp).le

/-- McShane extension on the auxiliary space, using Mathlib's
`LipschitzOnWith.extend_real`. The comparison from below already
makes the terminal map injective. -/
theorem extend_scalar [MetricSpace W] (e : Z → W)
    (lo : ∀ x y : Z, dist (x : V) y ≤ dist (e x) (e y))
    (hh : ∀ x y, |h x - h y| ≤ dist x y) :
    ∃ u : W → ℝ, (∀ x y, |u x - u y| ≤ dist x y) ∧ ∀ z : Z, u (e z) = h z := by
  have hi : Function.Injective e := by
    intro x y he
    have hd := lo x y
    rw [he, dist_self] at hd
    exact Subtype.ext (dist_le_zero.mp hd)
  let g : W → ℝ := Function.extend e (fun z : Z => h z) (fun _ => 0)
  have hg (z : Z) : g (e z) = h z := hi.extend_apply _ _ _
  have hl : LipschitzOnWith 1 g (Set.range e) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [hg, hg, Real.dist_eq, NNReal.coe_one, one_mul]
    exact (hh x y).trans (lo x y)
  obtain ⟨u, hu, he⟩ := hl.extend_real
  refine ⟨u, ?_, fun z => (he (Set.mem_range_self z)).symm.trans (hg z)⟩
  intro x y
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hu.dist_le_mul x y

/-- Restrict the width law. A ball of ambient radius `r` lies in an
auxiliary ball of radius `B*r`, so the variation constant increases
by at most `B`. The threshold decreases by that factor beforehand. -/
theorem Ordered.terminals [MetricSpace W] {L : Law W} {u : W → ℝ}
    (H : Ordered L dist u (1 / (4 * B)) c U) (hc : 0 ≤ c) (hb : 0 < B)
    (e : Z → W) (lo : ∀ x y : Z, dist (x : V) y ≤ dist (e x) (e y))
    (hi : ∀ x y : Z, dist (e x) (e y) ≤ B * dist (x : V) y)
    (he : ∀ z : Z, u (e z) = h z) :
    Ordered (L.pullback e) (fun x y : Z => dist (x : V) y) (fun z : Z => h z)
      (1/4) c (U * B) where
  lower x y := (mul_le_mul_of_nonneg_left (lo x y) hc).trans (H.lower _ _)
  varying := by
    intro x r hr
    rw [mul_assoc]
    refine le_trans ?_ (H.varying (e x) (B * r) (mul_nonneg hb.le hr))
    apply Finset.sum_le_sum
    intro i _
    split
    · rename_i hv
      obtain ⟨y, hy, hy'⟩ := hv
      have h₁ := (hi x y).trans (mul_le_mul_of_nonneg_left hy hb.le)
      rw [ite_eq_left ⟨e y, h₁, hy'⟩]
      exact le_rfl
    · split
      · exact L.pos _
      · exact le_rfl
  rising := by
    intro i hp x y hxy hx
    apply H.rising i hp (e x) (e y) _ hx
    rw [he, he]
    apply le_trans _ hxy
    rw [one_div, inv_mul_le_iff₀ (mul_pos (by norm_num) hb)]
    linarith only [hi x y]

/-- Apply the metric extension to a weighted auxiliary graph.
The width law is needed only at slope `1/(4B)`. -/
theorem of_width [Fintype V] [Fintype W] (hz : Z.Nonempty)
    (hh : ∀ x y, |h x - h y| ≤ dist x y) {K : SimpleGraph W} {l : W → W → ℝ}
    (hc : 0 ≤ c) (hu : 0 < U) (hb : 1 ≤ B)
    (width : Width K (1 / (4 * B)) c U) (hl : Lengths K l)
    (e : Z → W) (lo : ∀ x y : Z, dist (x : V) y ≤ distance K l (e x) (e y))
    (hi : ∀ x y : Z, distance K l (e x) (e y) ≤ B * dist (x : V) y) :
    Ambient dist Z h (c / (512 * (U * B))) := by
  let := hl.metric width.1
  obtain ⟨u, hu', he⟩ := extend_scalar e lo hh
  obtain ⟨L, _, _, H⟩ := width.2 l hl u hu'
  have hB := zero_lt_one.trans_le hb
  exact directed hz hh (mul_pos hu hB) (H.terminals hc hB e lo hi he)

#print axioms directed
#print axioms extend_scalar
#print axioms Ordered.terminals
#print axioms of_width

end GNRS.Extend
