import Proofs.Combinatorics.GNRSColumnSeparationMainDraw
import Proofs.Combinatorics.GNRSColumnChartSecondaryDraw

/-!
# A joint step of the two column systems

First sample the two height offsets, then the two radial offsets. One
mode and one orientation are shared by the whole space. All activation
coins are drawn before the independent interpolation tables. In
particular the update does not depend on which pair will test it.
-/

noncomputable section
open scoped Classical
set_option maxRecDepth 4000
namespace GNRS.Column.Root.Contour.Stage
open SimpleGraph Problem Separation Links.Schedule

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {F : R.Duo} {r s M : ℝ} {x y : V}
  {n : ℕ} (Z : D.Stage F r s M n)

/-- Four equally likely operations, each with one fair sign. -/
def modes : Draw (Fin 4 × Bool) :=
  Draw.ofWeights (fun _ => 1/8) (by intros; norm_num) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul]
    norm_num)

lemma mode_mass (m : Fin 4 × Bool) : modes.prob (fun b => b = m) = 1/8 := by
  unfold modes
  rw [Draw.prob_ofWeights]
  simp [mass]

/-- Stay, change the main system, change the secondary system, or
apply the ordered increment to the second system. -/
def mode (h j : Noises Bool n) (m : Fin 4 × Bool) (c : Set R.Index → Bool) : Draw R.Change :=
  if m.1 = 0 then Draw.pure (stay F)
  else if m.1 = 1 then Z.mainDraw h j c
  else if m.1 = 2 then Z.secondaryDraw h j m.2 c
  else Draw.pure (increment F Z.A Z.B m.2)

/-- The update distribution conditional on all four offsets. -/
def fixed (h j : Noises Bool n) : Draw R.Change :=
  modes.bind fun m => (Draw.coins (Set R.Index)).bind (Z.mode h j m)

/-- The entire finite distribution of the new planes and their signals. -/
def sample : Draw R.Change :=
  (Draw.noise Bool n).bind fun h => (Draw.noise Bool n).bind fun j => Z.fixed h j

theorem mode_valid (h j : Noises Bool n) (m : Fin 4 × Bool) (c : Set R.Index → Bool) :
    (Z.mode h j m c).Every (D.Advances r s F) := by
  unfold mode
  split
  · exact fun _ => Z.unchanged
  split
  · exact Z.mainDraw_valid h j c
  split
  · exact Z.secondary_valid h j m.2 c
  exact fun _ => Z.advanced m.2

/-- Legality and the two metadata invariants hold on every row of
the sampler, so subsequent steps can depend on that whole row. -/
theorem sample_valid : Z.sample.Every (D.Advances r s F) := by
  apply Draw.every_bind
  intro h
  apply Draw.every_bind
  intro j
  apply Draw.every_bind
  intro m
  exact Draw.every_bind _ _ (Z.mode_valid h j m)

#print axioms modes
#print axioms mode_mass
#print axioms mode
#print axioms fixed
#print axioms sample
#print axioms mode_valid
#print axioms sample_valid

end GNRS.Column.Root.Contour.Stage
