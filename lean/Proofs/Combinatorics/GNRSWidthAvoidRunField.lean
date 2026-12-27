import Proofs.Combinatorics.GNRSWidthAvoidDistance
import Proofs.Combinatorics.GNRSAssemblyScheduleBumps

/-!
# A perturbation for a run of active scales

The second construction of `sub:widthbag` in `Papers/gnrs-article.tex`.
Use the smaller of station distance and capped clearance in a part.
Multiply by an independent unit-interval draw indexed by the part
label. No station or vertex count occurs in the Lipschitz bound.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width.Avoid
open Metric Assembly Schedule

variable {X : Type*} [PseudoMetricSpace X] {r p : ℝ} {x y : X}

/-- The cap `r` is included in `Schedule.clearance`. -/
def amplitude (B : Set X) (label : X → X) (r : ℝ) (x : X) : ℝ :=
  min (infDist x B) (clearance label x r x)

lemma amplitude_nonneg (B : Set X) (label : X → X) (hr : 0 ≤ r) (x : X) :
    0 ≤ amplitude B label r x := by
  refine le_min infDist_nonneg ?_
  unfold clearance
  dsimp only
  split
  · exact le_min infDist_nonneg hr
  · exact hr

lemma amplitude_le (B : Set X) (label : X → X) (r : ℝ) (x : X) :
    amplitude B label r x ≤ r := by
  apply (min_le_right ..).trans
  unfold clearance
  dsimp only
  split
  · exact min_le_right ..
  · exact le_rfl

lemma amplitude_zero {B : Set X} (label : X → X) (hr : 0 ≤ r) (hx : x ∈ B) :
    amplitude B label r x = 0 :=
  le_antisymm ((min_le_left ..).trans (infDist_zero_of_mem hx).le)
    (amplitude_nonneg B label hr x)

lemma amplitude_ge {B : Set X} {label : X → X} (hr : 0 < r) (hp : p ≤ 1)
    (far : r ≤ infDist x B) (pad : Padded dist p r x label) :
    p*r ≤ amplitude B label r x :=
  le_min ((mul_le_of_le_one_left hr.le hp).trans far) (clearance_ge hr.le hp pad)

/-- Within a part the complement is the same subset at both points. -/
lemma amplitude_lip (B : Set X) {label : X → X} (r : ℝ) (eq : label x = label y) :
    |amplitude B label r x - amplitude B label r y| ≤ dist x y := by
  have lip (C : Set X) : |infDist x C - infDist y C| ≤ dist x y := by
    rw [← Real.dist_eq]
    exact ((lipschitz_infDist_pt C).dist_le_mul x y).trans (by simp)
  apply (abs_min_sub_min_le_max ..).trans
  refine max_le (lip B) ?_
  unfold clearance
  rw [eq]
  dsimp only
  split
  · exact (abs_min_sub_min_le_max ..).trans (max_le (lip _) (by simp))
  · simp

/-- The amplitude at a point is bounded by its distance to every
point in a different part. -/
lemma amplitude_cross (B : Set X) {label : X → X} (r : ℝ) (ne : label x ≠ label y) :
    amplitude B label r x ≤ dist x y := by
  have out : y ∈ {z | label z ≠ label x} := ne.symm
  apply (min_le_right ..).trans
  unfold clearance
  rw [dite_eq_left (show {z | label z ≠ label x}.Nonempty from ⟨y,out⟩)]
  exact (min_le_left ..).trans (infDist_le_dist_of_mem out)

variable [Fintype X]

/-- One real coefficient per possible part label, with a small index type. -/
def band (B : Set X) (label : X → X) (r : ℝ) (w : Fin (Fintype.card X) → ℝ) (x : X) :=
  amplitude B label r x * w (Fintype.equivFin X (label x))

theorem band_zero {B : Set X} (label : X → X) (hr : 0 ≤ r)
    (w : Fin (Fintype.card X) → ℝ) (hx : x ∈ B) : band B label r w x = 0 := by
  rw [band,amplitude_zero label hr hx,zero_mul]

/-- A contraction on every realized partition, including empty `B` where
the distance-to-set function conventionally vanishes everywhere. -/
theorem band_free [Nonempty X] (B : Set X) (label : X → X) (hr : 0 ≤ r)
    {w : Fin (Fintype.card X) → ℝ} (unit : ∀ i, w i ∈ Set.Icc (0:ℝ) 1) :
    Free dist B (band B label r w) := by
  have nn (z : X) : 0 ≤ band B label r w z :=
    mul_nonneg (amplitude_nonneg B label hr _) (unit _).1
  have le (z : X) : band B label r w z ≤ amplitude B label r z :=
    mul_le_of_le_one_right (amplitude_nonneg B label hr _) (unit _).2
  refine ⟨fun _ hx => band_zero label hr w hx, ?_, nn, ?_⟩
  · rcases B.eq_empty_or_nonempty with rfl | ⟨z,hz⟩
    · let z := Classical.arbitrary X
      exact ⟨z, le_antisymm ((le z).trans ((min_le_left ..).trans infDist_empty.le)) (nn z)⟩
    · exact ⟨z, band_zero label hr w hz⟩
  intro x y
  apply le_trans _ (show dist x y ≤ 3*dist x y by linarith only [dist_nonneg (x := x) (y := y)])
  by_cases eq : label x = label y
  · rw [band,band,eq,← sub_mul,abs_mul,abs_of_nonneg (unit _).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (unit _).2).trans (amplitude_lip B r eq)
  have upper := (le x).trans (amplitude_cross B r eq)
  have lower := (le y).trans (amplitude_cross B r (Ne.symm eq))
  rw [dist_comm y x] at lower
  exact abs_le.mpr ⟨by linarith only [nn x,lower], by linarith only [nn y,upper]⟩

#print axioms amplitude_nonneg
#print axioms amplitude_le
#print axioms amplitude_zero
#print axioms amplitude_ge
#print axioms amplitude_lip
#print axioms amplitude_cross
#print axioms band_zero
#print axioms band_free

end GNRS.Width.Avoid
