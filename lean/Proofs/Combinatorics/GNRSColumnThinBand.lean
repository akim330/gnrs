import Proofs.Combinatorics.GNRSColumnAtoms

/-!
# Thin-band interpolation, finite grid version

This is the statement labelled int:interpolation in the pinned
`interpolation.tex`, using one shared uniform finite table. Start
with `wide_exists` for the given midheight and source. By
`Wide.exact_dist`, the pseudodistance on that component is precisely
the intrinsic path distance. Names retain the representative at
switches in their domain, but agree on all copies of the switch.

The noncrossing contour is an input to this result. For graphs with
the two forbidden minors excluded, `GNRSColumnGeometryPlanar` supplies
the contour for any shortest-path predecessor tree.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root.Contour.Region
open SimpleGraph Links Interpolation

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {I : Set ℝ}
  {S : Region D I} {i j : R.Index} {s t r : ℝ}

variable (A : Data S.Point) {n m : ℕ}

open Separation

/-- Number of ancestors sufficient for every component. -/
def generations (ζ : ℝ) := ⌈15 / ζ⌉₊ + 3

lemma enough {ζ : ℝ} (slack : 0 < ζ) : 13 ≤ ζ * ((generations ζ : ℝ)-1) := by
  have h := (div_le_iff₀ slack).mp (Nat.le_ceil (15 / ζ))
  simp only [generations,Nat.cast_add,Nat.cast_ofNat]
  linarith only [h,slack]

variable [Fintype V]

/-- The conclusions for one input, simultaneously for every mesh.
The set L at a given location is fixed before drawing the table. -/
structure Interpolated (p : S.Point → ℝ) (E ζ : ℝ) (A : Data S.Point) : Prop where
  resolution : A.δ = E/8
  contraction : A.ζ = ζ
  noise : A.q = ζ * (E/8) / 20
  normalized : ∀ m : ℕ, ∑ a : Table A m, uniform a = 1
  error : ∀ {m} (hm : 0 < m) (a : Table A m) (x : S.Point), S.Here x.col →
    |Q A hm a x - p x| ≤ 6*(E/8)
  slope : ∀ {m} (hm : 0 < m) (a : Table A m) (x y : S.Point), S.Here x.col → S.Here y.col →
    |Q A hm a x - Q A hm a y| ≤ dist x y
  switches : ∀ {m} (hm : 0 < m) (a : Table A m) (x y : S.Point), S.Here x.col →
    y ∈ ball x 0 → Q A hm a x = Q A hm a y ∧ label A hm a x = label A hm a y
  finite : ∃ L : Set (Interpolation.Name × Set R.Index), L.Finite ∧
    ∀ {m : ℕ} (hm : 0 < m) (a : Table A m) (x : S.Point), label A hm a x ∈ L
  cones : ∀ {m} (hm : 0 < m) (a : Table A m) (x : S.Point), S.Here x.col →
    let c := label A hm a x
    S.Here (source A c).col ∧ (sign c.1 = -1 ∨ sign c.1 = 1) ∧
    Q A hm a x = intercept A hm a c + sign c.1 * dist (source A c) x
  local_names : ∀ (x : S.Point) (ρ : ℝ), S.Here x.col → 0 < ρ → ρ ≤ ζ*(E/8)/1000 →
    ∃ L : Finset (Interpolation.Name × Set R.Index), L.card ≤ 6*(generations ζ+1) ∧
    ∀ y : S.Point, S.Here y.col → dist x y ≤ ρ →
    ∀ {m : ℕ} (hm : 0 < m) (a : Table A m), label A hm a y ∈ L
  stable : ∀ (x : S.Point) (ρ : ℝ), S.Here x.col → 0 < ρ → ρ ≤ ζ*(E/8)/1000 →
    ∀ {m : ℕ} (hm : 0 < m),
    mass uniform (fun a : Table A m => ∃ y : S.Point, S.Here y.col ∧ dist x y ≤ ρ ∧
      label A hm a x ≠ label A hm a y) ≤
      (6*((generations ζ : ℝ)+1))^2 * (8*ρ + A.q / m) / A.q

/-- Construct the interpolation for an arbitrary strictly contracted
input specified on the chosen component by its path inequalities. -/
theorem Wide.interpolate (w : S.Wide) (p : S.Point → ℝ) {E ζ : ℝ}
    (pos : 0 < E) (slack : 0 < ζ) (small : ζ < 1)
    (width : 1000000*S.a ≤ ζ*(E/8))
    (lip : ∀ x y : S.Point, S.Here x.col → ∀ r, D.links.Travel I x.col x.ht y.col y.ht r →
      |p x - p y| ≤ (1-ζ)*r) :
    ∃ A : Data S.Point, Interpolated p E ζ A := by
  obtain ⟨A,res,con,eq⟩ := w.input p (δ := E/8) (by positivity) slack small lip
  have thin : Thin A := by rwa [Thin,con,res]
  have ball_size (ρ : ℝ) (h : ρ ≤ ζ*(E/8)/1000) :
      1000*ρ ≤ A.ζ*A.δ := by rw [con,res]; linarith
  have budget : 13 ≤ A.ζ * ((generations ζ : ℝ)-1) := by rw [con]; exact enough slack
  refine ⟨A,res,con,by rw [Data.q,con,res],?_,?_,?_,?_,finite_names A,?_,?_,?_⟩
  · intro m
    have nonzero : (Fintype.card (Table A m) : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    simp only [uniform,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_inv_cancel₀ nonzero]
  · intro m hm a x hx
    simpa only [res,eq x hx] using accurate hm a thin x hx
  · intro m hm a x y hx hy
    rw [w.exact_dist x y hx hy]
    exact intrinsic thin hm a hx hy
  · exact fun hm a _ _ hx hy => switch thin hx hy hm a
  · exact fun hm a x hx => ⟨source_here thin hm a x hx, sign_cases _, formula hm a x⟩
  · exact fun x ρ hx hr h => w.list thin hx hr (ball_size ρ h) budget
  · exact fun x ρ hx hr h {m} hm => w.stability thin hm hx hr (ball_size ρ h) budget

#print axioms enough
#print axioms Interpolated
#print axioms Wide.interpolate
end GNRS.Column.Root.Contour.Region
