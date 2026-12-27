import Proofs.Combinatorics.GNRSColumnChartDomain
import Proofs.Combinatorics.GNRSColumnChartVertical
import Proofs.Combinatorics.GNRSColumnThinBand

/-!
# Height shields and constants in original length units

The scale is r and the actual band width is κ·10⁶·r. Before conversion
to the threshold field a shield rises by 3r and its Lipschitz constant
is 1/(30000κ). Its random additive offset is on an endpoint grid.
Both types of clipping use the same lower noise width r/10⁵⁶, maximum
mesh r/m and sufficient ball radius r/10⁵⁸.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column
open Separation

namespace Competition
variable {r κ a c ρ δ : ℝ} {I X W : Type*} {m : ℕ}

/-- Raw shield with center value c and band starting at a. -/
def ramp (r κ a c h : ℝ) :=
  c - r + shield 0 a (κ * 10^6 * r) h / κ

/-- Back in threshold units the whole noisy ramp is exactly a height
branch, so a single rebase can be used on the whole winning set. -/
lemma ramp_record (hk : 0 < κ) (r a c δ h : ℝ) :
    κ * (ramp r κ a c h + δ) =
      shield (κ * (c - r + δ)) a (κ * 10^6 * r) h := by
  unfold ramp shield
  field_simp
  ring

lemma ramp_ends (h : ℝ) (edge : h ≤ a ∨ a + κ * 10^6 * r ≤ h) :
    ramp r κ a c h = c - r := by
  have le : min (h-a) (a + κ*10^6*r - h) ≤ 0 :=
    min_le_iff.mpr (edge.imp sub_nonpos.mpr sub_nonpos.mpr)
  have off := (min_le_right (3 * (κ*10^6*r) / 1000000) _).trans
    (div_nonpos_of_nonpos_of_nonneg le (by norm_num : (0 : ℝ) ≤ 30000))
  simp only [ramp, shield, max_eq_left off, zero_div, add_zero]

/-- The plateau includes the interval obtained by removing the outer
tenths of the band, including equality at those two thresholds. -/
lemma ramp_top (hr : 0 < r) (hk : 0 < κ) (h : ℝ)
    (left : a + κ*10^6*r/10 ≤ h) (right : h ≤ a + κ*10^6*r - κ*10^6*r/10) :
    ramp r κ a c h = c + 2*r := by
  have pos := mul_pos hk hr
  have lower : 3 * (κ*10^6*r) / 1000000 ≤ min (h-a) (a + κ*10^6*r - h) / 30000 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 30000)]
    exact le_min (by linarith only [left,pos]) (by linarith only [right,pos])
  rw [ramp,shield,min_eq_left lower,max_eq_right (by positivity)]
  field_simp
  ring

lemma ramp_lip (hk : 0 < κ) (r a c v w : ℝ) :
    |ramp r κ a c v - ramp r κ a c w| ≤ (|v-w|/30000)/κ := by
  rw [ramp,ramp,add_sub_add_left_eq_sub,← sub_div,abs_div,abs_of_pos hk]
  exact div_le_div_of_nonneg_right (shield_slope ..) hk.le

/-- Discrete offset on the full interval [0,E], for any positive number
of mesh intervals. Both endpoints are permitted. -/
lemma grid_range (hm : 0 < m) {E : ℝ} (pos : 0 ≤ E) (j : Fin (m+1)) :
    0 ≤ E / m * j.val ∧ E / m * j.val ≤ E := by
  have le : (j.val : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  exact ⟨by positivity, (mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ E / m)).trans_eq
    (div_mul_cancel₀ _ (by exact_mod_cast hm.ne'))⟩

/-- The common normalization for either kind of independently shifted
branch. Formulas are measured in physical lengths, before κ scaling. -/
lemma grid_list (hr : 0 < r) (hm : 0 < m) {E : ℝ}
    (large : r/10^56 ≤ E) (small : E ≤ r)
    (f : X → ℝ) (x : X) (tag : Noises I m → W) (slot : I)
    (slope : ∀ y, |f y - f x| ≤ ρ / κ) :
    Listed x (r/10^56) (r/m) (ρ/κ) {slot} (shifted f tag slot (E/m)) 1 := by
  have ep : 0 < E := lt_of_lt_of_le (by positivity) large
  exact shifted_list f tag slot slope (by positivity)
    (div_le_div_of_nonneg_right small (by positivity))
    (large.trans_eq (div_mul_cancel₀ _ (by exact_mod_cast hm.ne')).symm)

lemma ramp_list (hr : 0 < r) (hk : 0 < κ) (hm : 0 < m) {E : ℝ}
    (large : r/10^56 ≤ E) (small : E ≤ r) (a c : ℝ)
    (h : X → ℝ) (x : X) (tag : Noises I m → W) (slot : I)
    (height : ∀ y, |h y - h x| ≤ ρ) :
    Listed x (r/10^56) (r/m) (ρ/κ) {slot}
      (shifted (fun y => ramp r κ a c (h y)) tag slot (E/m)) 1 := by
  refine grid_list hr hm large small _ _ _ _ (fun y => (ramp_lip hk ..).trans ?_)
  exact div_le_div_of_nonneg_right (by linarith only [height y,abs_nonneg (h y - h x)]) hk.le

/-- Uniform raw variation allowance, including the ordered branch. -/
lemma slope_room (hk : 0 < κ) (tiny : κ ≤ 1/10^6) (hr : 0 ≤ ρ) : 5*ρ ≤ ρ/κ := by
  rw [le_div_iff₀ hk]
  linarith only [mul_le_mul_of_nonneg_left tiny hr,hr]

#print axioms ramp_record
#print axioms ramp_ends
#print axioms ramp_top
#print axioms ramp_lip
#print axioms grid_range
#print axioms grid_list
#print axioms ramp_list
#print axioms slope_room
end Competition

namespace Root.Contour.Region
open SimpleGraph Interpolation Competition
variable {V I X W : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {J : Set ℝ} {S : Region D J}
  {A : Data S.Point} {m : ℕ} {ρ r κ : ℝ}

/-- A test ball seen in the current band. This includes all copies of
each switch. Its radius ρ is in original length units. -/
structure Views (S : Region D J) (view : X → S.Point) (x : X) (ρ : ℝ) : Prop where
  here : S.Here (view x).col
  paths : ∀ y, view y ∈ ball (view x) ρ

namespace Views
variable {view : X → S.Point} {x : X} (h : Views S view x ρ)
include h

lemma within (y : X) : dist (view y) (view x) ≤ ρ := by
  obtain ⟨r,hr,p⟩ := h.paths y
  exact (p.back.bounds S.B).trans hr

lemma reaches (y : X) : S.Here (view y).col := reachable h.here (h.paths y)

lemma height (y : X) : |(view y).ht - (view x).ht| ≤ ρ := by
  obtain ⟨r,hr,p⟩ := h.paths y
  exact p.height.trans hr

/-- Generic estimate at the shared noise width for both interpolation
slacks. It only needs the width hypotheses of the interpolation itself. -/
theorem cones [Fintype V] {p : S.Point → ℝ} {E ζ : ℝ}
    (interp : Interpolated p E ζ A) (width : 10^6 * S.a ≤ ζ*(E/8))
    (hr : 0 < r) (hk : 0 < κ) (tiny : κ ≤ 1/10^6)
    (low : r/10^56 ≤ ζ*(E/8)/20) (high : ζ*(E/8)/20 ≤ r)
    (rad : ρ ≤ r/10^58) (hm : 0 < m) (slot : Key A ↪ I) (c : ℝ) (σ : Bool)
    (tag : Noises I m → Interpolation.Name × Set R.Index → W) :
    Listed x (r/10^56) (r/m) (ρ/κ) (Set.range slot) (signedInput A hm slot view c σ tag)
      (6 * (generations ζ + 1)) := by
  have pos : 0 ≤ ρ := dist_nonneg.trans (h.within x)
  have thin : Thin A := by
    rw [Thin,interp.resolution,interp.contraction]
    norm_num at width ⊢
    exact width
  refine signed_list thin hm slot view x h.here h.paths pos ?_ ?_ ?_ ?_ ?_ c σ tag
  · rw [interp.resolution,interp.contraction]
    linarith only [hr,rad,low]
  · rw [← interp.contraction]
    exact enough A.slack
  · rw [interp.noise]
    exact low
  · rw [interp.noise]
    exact div_le_div_of_nonneg_right high (by positivity)
  · linarith only [slope_room hk tiny pos,pos]

#print axioms within
#print axioms reaches
#print axioms height
#print axioms cones
end Views
end Root.Contour.Region
end GNRS.Column
