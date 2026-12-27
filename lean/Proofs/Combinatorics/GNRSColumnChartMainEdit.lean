module

public import Proofs.Combinatorics.GNRSColumnChartMainBatch
public import Proofs.Combinatorics.GNRSColumnChartStops

/-!
# Legality of simultaneous main clipping

The whole-cell height endpoints are protected by the ramp. A switch
leaving an available cell creates a literal frontier witness, even
where the two representatives have the same intrinsic distance.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Column.Root.Contour.Region.MainBatch
open SimpleGraph Set Links Interpolation Separation Competition

variable {V I B : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {J : Set ℝ} {S : Region D J}
  {r κ low : ℝ} {m : ℕ} {F : Plane (R.Index × ℝ)}
  {A : Valid D κ r false F}
  (M : MainBatch A S B I m low) (hk : 0 < κ) (a : Noises I m)
  (hr : 0 < r) (tiny : κ ≤ 1/10^6)

include hr tiny in
lemma tests : (M.round hk a).Tests := by
  constructor
  · intro b x here dom
    have near := (abs_le.mp ((M.clip b).variation x dom)).1
    have err := (abs_le.mp ((M.clip b).interp.error M.hm (a ∘ (M.draw b).cone) x here)).2
    change ((M.clip b).offer M.hm (M.draw b) κ low a x).1 - A.old true (x.col,x.ht) ≤ _
    rw [← M.agrees b x dom,(M.clip b).formula,sub_le_iff_le_add]
    apply (min_le_left ..).trans
    linarith only [near,err,hr,(M.clip b).variation.cap hr x]
  · intro b x y hx hy _ _ t path _
    have nn := (abs_nonneg _).trans path.height
    have inter := ((M.clip b).interp.slope M.hm (a ∘ (M.draw b).cone) x y hx hy).trans
      (path.bounds S.B)
    change κ * (((M.clip b).offer M.hm (M.draw b) κ low a x).1 -
      ((M.clip b).offer M.hm (M.draw b) κ low a y).1) ≤ _
    rw [(M.clip b).formula,(M.clip b).formula]
    apply (mul_le_mul_of_nonneg_left (le_abs_self _) hk.le).trans
    apply min_scaled hk _ (ramp_scaled hk _ _ _ path.height)
    rw [sub_sub_sub_cancel_right]
    exact short_scaled tiny nn (by linarith only [inter,nn])
  · intro b x _ dom t
    obtain ⟨z,hz,bt,stop⟩ := band_exit M.band x.mem t
    refine ⟨z,hz,bt,dom,?_⟩
    rcases stop with rfl | edge
    · exact .inl rfl
    right
    have off := (M.clip b).ends M.hm (M.draw b) hr κ low a ⟨x.col,z,hz⟩ dom edge
    rw [M.agrees b ⟨x.col,z,hz⟩ dom] at off
    exact off.trans (sub_le_self _ (by positivity))
  · intro b x here dom j sw
    by_cases hj : j ∈ (M.clip b).C
    · exact .inl hj
    right
    have front := (M.clip b).switch_frontier x dom j sw hj
    have off := main_frontier hr here front (M.clip b).variation (M.clip b).interp M.hm
      (a ∘ (M.draw b).cone)
    change ((M.clip b).offer M.hm (M.draw b) κ low a x).1 ≤ A.old true (x.col,x.ht)
    rw [(M.clip b).formula,← M.agrees b x dom]
    exact (min_le_left ..).trans (off.trans (sub_le_self _ (by positivity)))

include hr tiny in
theorem edit [Fintype B] : Plane.Edit D.links.metric Prod.snd r F
    ((M.award hk a).new A) ((M.award hk a).signal F κ) :=
  (M.tests hk a hr tiny).edit hk tiny hr
end GNRS.Column.Root.Contour.Region.MainBatch
