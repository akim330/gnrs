module

public import Proofs.Combinatorics.GNRSColumnChartSecondaryBatch
public import Proofs.Combinatorics.GNRSColumnChartStops

/-!
# Legality of simultaneous secondary clipping

Distance interpolation protects the domain boundary in an old ordered
chart. In an ordinary chart the ordered support protects places where
the old field drops too much. Both branches are read along the same
old path. The height shield handles endpoints of the new band.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Column.Root.Contour.Region.SecondaryBatch
open SimpleGraph Set Links Interpolation Separation Competition

variable {V I B : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {J : Set ℝ} {S : Region D J}
  {r κ low : ℝ} {m : ℕ} {F : Plane (R.Index × ℝ)}
  {A : Valid D κ r true F}
  (M : SecondaryBatch A S B I m low) (hk : 0 < κ) (a : Noises I m)
  (hr : 0 < r) (tiny : κ ≤ 1/10^6)

include hr tiny in
lemma tests : (M.round hk a).Tests := by
  constructor
  · intro b x here dom
    have close := (abs_le.mp (M.eligible b x here dom).2.2.2.1).2
    have err := (abs_le.mp ((M.clip b).interp.error M.hm (a ∘ (M.draw b).cone) x here)).1
    have nn : 0 ≤ (M.clip b).F.gap x := dist_nonneg
    change ((M.clip b).offer M.hm (M.draw b) κ low a x).1 - A.old M.σ (x.col,x.ht) ≤ _
    rw [← M.agrees b x here dom, (M.clip b).formula]
    dsimp only
    rw [sub_le_iff_le_add]
    apply (min_le_right ..).trans
    split
    · exact (min_le_left ..).trans (by linarith only [close,err,nn,hr])
    linarith only [close,err,nn,hr]
  · intro b x y hx hy dx dy t path prev
    have nn := (abs_nonneg _).trans path.height
    have inter := ((M.clip b).interp.slope M.hm (a ∘ (M.draw b).cone) x y hx hy).trans
      (path.bounds S.B)
    change κ * (((M.clip b).offer M.hm (M.draw b) κ low a x).1 -
      ((M.clip b).offer M.hm (M.draw b) κ low a y).1) ≤ _
    rw [(M.clip b).formula,(M.clip b).formula]
    dsimp only
    apply (mul_le_mul_of_nonneg_left (le_abs_self _) hk.le).trans
    apply min_scaled hk (ramp_scaled hk _ _ _ path.height)
    have shallow (c : ℝ) : κ * |(c - Q (M.clip b).A M.hm (a ∘ (M.draw b).cone) x) -
        (c - Q (M.clip b).A M.hm (a ∘ (M.draw b).cone) y)| ≤ t/10000 := by
      rw [sub_sub_sub_cancel_left,abs_sub_comm]
      exact short_scaled tiny nn (by linarith only [inter,nn])
    split
    · rename_i ordinary
      apply min_scaled hk (shallow _)
      obtain ⟨e,_,_,_,sx⟩ := M.eligible b x hx dx
      have sy := (M.eligible b y hy dy).2.2.2.2
      change D.links.Travel (A.model (F.name (x.col,x.ht))).band _ _ _ _ _ at prev
      rw [e] at prev
      have lip := (A.model (M.key b)).support_slope (x := point x) (y := point y) (M.target b) prev
      rw [sx ordinary,sy ordinary]
      apply short_scaled tiny nn
      unfold point at lip
      rw [abs_le] at lip ⊢
      constructor <;> linarith only [nn,lip.1,lip.2]
    exact shallow _
  · intro b x here dom t
    obtain ⟨z,hz,bt,stop⟩ := band_exit M.band x.mem t
    rcases (M.clip b).stop M.interval x dom hz with on | ⟨w,hw,hit,eq⟩
    · refine ⟨z,hz,bt,on,?_⟩
      rcases stop with rfl | edge
      · exact .inl rfl
      right
      have close := (abs_le.mp (M.eligible b ⟨x.col,z,hz⟩ here on).2.2.2.1).2
      have off := (M.clip b).ends M.hm (M.draw b) hr κ low a ⟨x.col,z,hz⟩ close edge
      rw [M.agrees b ⟨x.col,z,hz⟩ here on] at off
      exact off.trans (sub_le_self _ (by positivity))
    · refine ⟨w,hw,uIcc_subset_uIcc left_mem_uIcc bt hit,eq.le,.inr ?_⟩
      have off := (M.clip b).edge M.hm (M.draw b) hr (M.boundary b) κ low ⟨x.col,w,hw⟩ here eq a
      rw [M.agrees b ⟨x.col,w,hw⟩ here eq.le] at off
      exact off.trans (sub_le_self _ (by positivity))
  · intro b x _ dom j sw
    exact .inl ((M.clip b).switch_domain x dom j sw)

include hr tiny in
theorem edit [Fintype B] : Plane.Edit D.links.metric Prod.snd r F
    ((M.award hk a).new A) ((M.award hk a).signal F κ) :=
  (M.tests hk a hr tiny).edit hk tiny hr
end GNRS.Column.Root.Contour.Region.SecondaryBatch
