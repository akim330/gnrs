import Proofs.Combinatorics.GNRSWidthAvoidRunField

/-!
# The run launch test

In `sub:widthbag` of `Papers/gnrs-article.tex`, the coefficient for the
part of the tested point has a definite amplitude after padding. It
does not affect the other endpoint or any station level. The same
experiment and constants work for every eligible pair in the run.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width.Avoid
open Metric

variable {I : Type} [Fintype I] {n : ℕ}

/-- Fresh independent draws on the same finite unit grid. -/
def cube (I : Type) [Fintype I] (n : ℕ) := Trial.independent fun _ : I => grid n

theorem cube_unit (I : Type) [Fintype I] (n : ℕ) :
    (cube I n).All fun w => ∀ i, w i ∈ Set.Icc (0:ℝ) 1 :=
  fun j i => grid_unit n (j i)

omit [Fintype I] in
lemma update_zero [DecidableEq I] {w : I → ℝ}
    (unit : ∀ j, w j ∈ Set.Icc (0:ℝ) 1) (i : I) :
    ∀ j, Function.update w i 0 j ∈ Set.Icc (0:ℝ) 1 := by
  intro j
  by_cases eq : j = i
  · rw [eq, Function.update_self]
    exact ⟨le_rfl,zero_le_one⟩
  · rw [Function.update_of_ne eq]
    exact unit _

theorem cube_lower [DecidableEq I] {c : ℝ} (i : I) (p : (I → ℝ) → Prop)
    (cond : ∀ w : I → ℝ, (∀ j, w j ∈ Set.Icc (0:ℝ) 1) →
      c ≤ (grid n).chance (fun u => p (Function.update w i u))) :
    c ≤ (cube I n).chance p := by
  apply Trial.chance_refresh (fun _ => grid n) i
  intro j
  have h := cond _ (cube_unit I n j)
  convert h using 1
  apply congrArg (grid n).chance
  funext u
  apply congrArg p
  funext t
  by_cases eq : t = i
  · simp only [eq, Function.update_self]
  · simp only [Function.update, dite_eq_right eq]
    rfl

variable {X : Type*} [PseudoMetricSpace X] [Fintype X] [Nonempty X]
  {H R h0 : X → ℝ} {A B : Set X} {π label : X → X}
  {k m : ℕ} {M b a γ p s : ℝ} {x y : X}

theorem band_pair (cfg : Parameters k m (a*p*γ/2) 1 (1/2))
    (S : Station dist H R A B π k m M b) (hM : 0 < M) (ha : 0 < a) (small : a ≤ 1)
    (hp : 0 < p) (hp' : p ≤ 1) (hg : 0 < γ) (hg' : γ ≤ 1/8) (hs : 0 < s)
    (parts : Parts dist (γ*s) label) (base : Prepared dist H h0 a)
    (lo : s ≤ dist x y) (hi : dist x y ≤ 2*s)
    (far : γ*s ≤ infDist x B) (pad : Padded dist p (γ*s) x label) :
    1/2 ≤ ((cube _ cfg.n₀).map (band B label (γ*s))).chance
      (PairTest h0 a B x y (cfg.δ*dist x y)) := by
  let i := Fintype.equivFin X (label x)
  have rad : γ*s < dist x y := by
    linarith only [lo,hs,mul_le_mul_of_nonneg_right hg' hs.le]
  have hr := mul_pos hg hs
  have diff : Fintype.equivFin X (label y) ≠ i := by
    intro eq
    exact rad.not_ge (parts x y ((Fintype.equivFin X).injective eq).symm)
  rw [Trial.chance_map]
  apply cube_lower i
  intro w unit
  conv_lhs => rw [show (1:ℝ)/2 = 1-1/2 by norm_num]
  let f (u : ℝ) := band B label (γ*s) (Function.update w i u)
  apply cfg.pair S le_rfl (hs.trans_le lo) hM ha base
    (band_free B label hr.le (update_zero unit i)) (v := amplitude B label (γ*s) x)
    (f := f)
  · intro u z hz
    exact (band_zero label hr.le _ hz).trans (band_zero label hr.le _ hz).symm
  · intro u
    simp only [f,band,Function.update_of_ne diff]
  · intro u t
    simp only [f,band,i,Function.update_self,mul_sub]
  · have amp := amplitude_ge hr hp' far pad
    linarith only [mul_le_mul_of_nonneg_left amp ha.le,
      mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ a*p*γ)]
  · rw [one_mul]
    exact (mul_le_of_le_one_left (amplitude_nonneg B label hr.le x) small).trans
      ((amplitude_le B label _ _).trans rad.le)

end GNRS.Width.Avoid

namespace GNRS.Width
open Avoid Assembly Problem SimpleGraph Chop

namespace Display
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {n k : ℕ} {l : V → V → ℝ}
  {T : Decomposition G n} {a α γ s : ℝ} {h : V → ℝ} (P : Display T l h k a)
  {B : Set V} {i : Fin (n+1)}

/-- Draw the partition first. Conditional on padding, vary only the
coefficient indexed by the part of the first endpoint. -/
theorem run (cfg : Parameters k (perScale k a) (α*radius k*γ/2) 1 (1/2))
    (ha : 0 < α) (small : α ≤ 1) (hg : 0 < γ) (hg' : γ ≤ 1/8)
    (hs : 0 < s) (sub : B ⊆ T.bag i) :
    ∃ Q : Trial (P.X → ℝ), Q.All (Free P.D (P.record B)) ∧
      ∀ h0, Prepared P.D P.H h0 α → ∀ x y, s ≤ distance G l x y →
        distance G l x y ≤ 2*s → γ*s ≤ P.toBag B x →
        prob (k+1) * (1/2) ≤ Q.chance
          (PairTest h0 α (P.record B) (.inl x) (.inl y) (cfg.δ*distance G l x y)) := by
  let _ := P.metric
  have ne := P.gc.nonempty
  obtain ⟨U,good⟩ := P.padded (mul_pos hg hs)
  let draw (label : P.X → P.X) :=
    (cube _ cfg.n₀).map (band (P.record B) label (γ*s))
  refine ⟨U.bind draw, ?_, ?_⟩
  · apply Trial.bind_all
    intro j t
    exact band_free _ _ (mul_pos hg hs).le (cube_unit _ _ t)
  intro h0 base x y lo hi far
  rw [← P.D_true x y] at lo hi ⊢
  rw [← P.reach_true] at far
  apply U.chance_cond (good.pad (.inl x)) (by norm_num)
  intro j pad
  exact band_pair cfg (P.station sub) (zero_lt_one.trans_le (cover_pos k)) ha small
    (radius_pos k) ((radius_le k).trans (by norm_num)) hg hg' hs
    (good.parts j) base lo hi far pad

end Display

#print axioms Avoid.cube_unit
#print axioms Avoid.update_zero
#print axioms Avoid.cube_lower
#print axioms Avoid.band_pair
#print axioms Display.run

end GNRS.Width
