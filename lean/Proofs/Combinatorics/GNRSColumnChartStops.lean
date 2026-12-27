import Proofs.Combinatorics.GNRSColumnChartGlue
import Proofs.Combinatorics.GNRSColumnChartSecondary

/-!
# Actual vertical and switch boundaries of both clipping domains

An available main cell is constant on each vertical line within
the band. A secondary seed domain may leave the line earlier, at an
exact level of distance to its seed set. We stop at that level or the
band endpoint, whichever is needed for the one-sided estimate.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root.Contour.Region
open SimpleGraph Set Links Interpolation Competition Separation

variable {V I W : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {J : Set ℝ} {S : Region D J}
  {r κ u v : ℝ} {m : ℕ}

/-- An intermediate point of the segment that ends on the boundary
if its final height is not in the band. -/
lemma band_exit (eq : J = Icc u v) {x : ℝ} (inside : x ∈ J) (t : ℝ) :
    ∃ z ∈ J, z ∈ uIcc x t ∧ (z = t ∨ z ≤ u ∨ v ≤ z) := by
  subst J
  by_cases lo : t < u
  · exact ⟨u,⟨le_rfl,inside.1.trans inside.2⟩,
      mem_uIcc.mpr (.inr ⟨lo.le,inside.1⟩),.inr (.inl le_rfl)⟩
  by_cases hi : v < t
  · exact ⟨v,⟨inside.1.trans inside.2,le_rfl⟩,
      mem_uIcc.mpr (.inl ⟨inside.2,hi.le⟩),.inr (.inr le_rfl)⟩
  exact ⟨t,⟨le_of_not_gt lo,le_of_not_gt hi⟩,right_mem_uIcc,.inl rfl⟩

omit [Fintype V] in
/-- The intermediate value theorem on one vertical segment of the
narrow band. The cap causes no issue because the distance is short. -/
lemma Seeds.vertical_gap (F : Seeds S) (convex : OrdConnected J)
    (x : S.Point) {z : ℝ} (hz : z ∈ J) (small : F.gap x ≤ r)
    (large : r ≤ F.gap ⟨x.col,z,hz⟩) :
    ∃ (w : ℝ) (hw : w ∈ J), w ∈ uIcc x.ht z ∧ F.gap ⟨x.col,w,hw⟩ = r := by
  let g (t : ℝ) := if ht : t ∈ J then F.gap ⟨x.col,t,ht⟩ else 0
  have eq (t : ℝ) (ht : t ∈ J) : g t = F.gap ⟨x.col,t,ht⟩ := dite_eq_left ht
  have sub := convex.uIcc_subset x.mem hz
  have lip : LipschitzOnWith 1 g (uIcc x.ht z) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro u hu v hv
    rw [Real.dist_eq,Real.dist_eq,eq _ (sub hu),eq _ (sub hv)]
    simp only [NNReal.coe_one,one_mul]
    exact (F.short _ _).trans ((line_travel (sub hu) (sub hv)).bounds S.B)
  have bt : r ∈ uIcc (g x.ht) (g z) := by
    rw [eq x.ht x.mem,eq z hz]
    exact mem_uIcc.mpr (.inl ⟨small,large⟩)
  obtain ⟨w,hw,e⟩ := intermediate_value_uIcc lip.continuousOn bt
  exact ⟨w,sub hw,hw,(eq _ (sub hw)).symm.trans e⟩

lemma SecondaryClip.stop (M : SecondaryClip S r) (convex : OrdConnected J)
    (x : S.Point) (hx : M.domain x) {z : ℝ} (hz : z ∈ J) :
    M.domain ⟨x.col,z,hz⟩ ∨
      ∃ (w : ℝ) (hw : w ∈ J), w ∈ uIcc x.ht z ∧ M.F.gap ⟨x.col,w,hw⟩ = r/10^8 := by
  rcases le_total (M.F.gap ⟨x.col,z,hz⟩) (r/10^8) with h|h
  · exact .inl h
  exact .inr (M.F.vertical_gap convex x hz hx h)

lemma SecondaryClip.switch_domain (M : SecondaryClip S r) (x : S.Point) (hx : M.domain x)
    (j : R.Index) (sw : D.links.Switch x.col j x.ht) : M.domain ⟨j,x.ht,x.mem⟩ := by
  have h := (M.F.short x ⟨j,x.ht,x.mem⟩).trans (((Travel.start x.mem).cross sw).bounds S.B)
  have e := sub_eq_zero.mp (abs_nonpos_iff.mp h)
  unfold domain
  rw [← e]
  exact hx

lemma MainClip.switch_frontier (M : MainClip S r) (x : S.Point) (hx : x.col ∈ M.C)
    (j : R.Index) (sw : D.links.Switch x.col j x.ht) (out : j ∉ M.C) : x ∈ S.frontier M.C :=
  ⟨hx,j,⟨fun h => out (h ▸ hx),x.ht,x.mem,sw⟩,out⟩

/-- Intersecting proposals costs the larger slope, never their sum. -/
lemma min_scaled (hk : 0 < κ) {a b c d t : ℝ}
    (left : κ * |a - b| ≤ t) (right : κ * |c - d| ≤ t) :
    κ * |min a c - min b d| ≤ t := by
  have h := mul_le_mul_of_nonneg_left (abs_min_sub_min_le_max a c b d) hk.le
  rw [mul_max_of_nonneg _ _ hk.le] at h
  exact h.trans (max_le left right)

lemma short_scaled (tiny : κ ≤ 1/10^6) {a t : ℝ}
    (ht : 0 ≤ t) (h : |a| ≤ 5*t) : κ * |a| ≤ t/10000 :=
  (mul_le_mul tiny h (abs_nonneg _) (by norm_num)).trans (by linarith only [ht])

lemma ramp_scaled (hk : 0 < κ) (low c δ : ℝ) {x y t : ℝ} (h : |y-x| ≤ t) :
    κ * |(ramp r κ low c x + δ) - (ramp r κ low c y + δ)| ≤ t/10000 := by
  rw [add_sub_add_right_eq_sub]
  have le := (le_div_iff₀' hk).mp (ramp_lip hk r low c x y)
  rw [abs_sub_comm y x] at h
  exact le.trans (by linarith only [h,abs_nonneg (x-y)])

#print axioms band_exit
#print axioms Seeds.vertical_gap
#print axioms SecondaryClip.stop
#print axioms SecondaryClip.switch_domain
#print axioms MainClip.switch_frontier
#print axioms min_scaled
#print axioms short_scaled
#print axioms ramp_scaled
end GNRS.Column.Root.Contour.Region
