import Proofs.Combinatorics.GNRSColumnSeparationKeys
import Proofs.Combinatorics.GNRSColumnStage

/-!
# Joint probability of the four radial padding conditions

The two queried vertices need not lie in one broad component. Their
radial functions are computed before exposing the offsets. The same
two offsets can be used everywhere because only four scalar boundary
tests matter to this pair.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root.Contour
open SimpleGraph Problem Separation Links.Schedule

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {F : R.Duo} {r s M δ : ℝ} {n : ℕ}

omit [Fintype V] in
/-- The grid correction is at most one ten-thousandth of a layer.
One eighth is enough for each of the four union-bound terms. -/
lemma Region.radial_bad {I : Set ℝ} (S : D.Region I) (i : R.Index) (slot : Bool)
    (pos : 0 < δ) (hn : 10000 ≤ n) :
    (Draw.noise Bool n).prob (fun j => ¬
      S.padded (Tiling.low δ (j slot) (S.b i)) δ (δ/50) i) ≤ 1/8 := by
  have count : (10000:ℝ) ≤ n := by exact_mod_cast hn
  have step : Tiling.step δ n ≤ δ/10000 :=
    div_le_div_of_nonneg_left pos.le (by norm_num) (by linarith only [count])
  have near := Tiling.estimate slot n pos (S.b i) (by positivity : 0 ≤ δ/50)
  rw [← Draw.noise_prob] at near
  refine le_trans (Draw.prob_mono _ ?_) (near.trans ?_)
  · exact fun _ bad => by_contra fun avoid => bad (radialKey.padded pos avoid)
  rw [div_le_iff₀ pos]
  linarith only [step,pos]

namespace Stage
variable (Z : D.Stage F r s M n) (h : Noises Bool n) (k : (Z.broad h).Levels) (x y : V)

/-- Test the broad and fine radial layers in the actual component
which supplied the radial function for that endpoint. -/
structure Padded (j : Noises Bool n) : Prop where
  main_x : let S := (Z.broad h).piece ((Z.broad h).slot k (.inl x))
           S.padded (Tiling.low (r/1000) (j false) (S.b (.inl x)))
             (r/1000) (r/1000/50) (.inl x)
  main_y : let S := (Z.broad h).piece ((Z.broad h).slot k (.inl y))
           S.padded (Tiling.low (r/1000) (j false) (S.b (.inl y)))
             (r/1000) (r/1000/50) (.inl y)
  fine_x : let S := (Z.broad h).piece ((Z.broad h).slot k (.inl x))
           S.padded (Tiling.low (r/10^14) (j true) (S.b (.inl x)))
             (r/10^14) (r/10^14/50) (.inl x)
  fine_y : let S := (Z.broad h).piece ((Z.broad h).slot k (.inl y))
           S.padded (Tiling.low (r/10^14) (j true) (S.b (.inl y)))
             (r/10^14) (r/10^14/50) (.inl y)

/-- A common radial shift draw satisfies all the tests with probability
at least one half, conditional on any height tiling and broad level. -/
theorem padded_chance (hn : 10000 ≤ n) :
    1/2 ≤ (Draw.noise Bool n).prob (Z.Padded h k x y) := by
  let T := Z.broad h
  let S (z : V) := T.piece (T.slot k (.inl z))
  let bad (z : V) (a : Bool) (w : ℝ) (j : Noises Bool n) :=
    ¬ (S z).padded (Tiling.low w (j a) ((S z).b (.inl z))) w (w/50) (.inl z)
  let d := Draw.noise Bool n
  have either (a : Bool) (w : ℝ) (hw : 0 < w) :
      d.prob (fun j => bad x a w j ∨ bad y a w j) ≤ 1/8 + 1/8 :=
    (d.prob_union _ _).trans (add_le_add ((S x).radial_bad _ _ hw hn)
      ((S y).radial_bad _ _ hw hn))
  have l := either false (r/1000) (div_pos Z.pos (by norm_num))
  have f := either true (r/10^14) (div_pos Z.pos (by norm_num))
  have whole : d.prob (fun j => ¬ Z.Padded h k x y j) ≤ 1/8 + 1/8 + (1/8 + 1/8) := by
    refine le_trans (d.prob_mono ?_) ((d.prob_union _ _).trans (add_le_add l f))
    intro j miss
    by_contra! h
    exact miss ⟨not_not.mp h.1.1,not_not.mp h.1.2,not_not.mp h.2.1,not_not.mp h.2.2⟩
  rw [d.prob_not] at whole
  change 1/2 ≤ d.prob _
  linarith only [whole]

end Stage

#print axioms Region.radial_bad
#print axioms Stage.padded_chance

end GNRS.Column.Root.Contour
