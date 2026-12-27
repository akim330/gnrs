import Proofs.Combinatorics.GNRSExtendFraction
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# One terminal ball for all changing rows

The radius and center in `lem:extend` depend only on the ordered
pair of ambient vertices. If both denominators of one changing row
are small, the nearby active and inactive terminals for that row
force the directed slack to be large. The row-specific witnesses
are kept separate from the common choice of center.
-/

noncomputable section
namespace GNRS.Extend
open Metric

variable {V : Type*} [MetricSpace V] {Z : Set V} {h : V → ℝ} {x y : V}

/-- The common scale for the ordered pair. -/
def radius (Z : Set V) (x y : V) : ℝ :=
  max (dist x y) (max (infDist x Z) (infDist y Z))

lemma radius_pos (Z : Set V) (hne : x ≠ y) : 0 < radius Z x y :=
  (dist_pos.mpr hne).trans_le (le_max_left _ _)

/-- A nearest terminal is attained on a nonempty finite set. -/
lemma nearest [Finite V] (hz : Z.Nonempty) (x : V) :
    ∃ z : Z, infDist x Z = dist x z := by
  obtain ⟨z, h, he⟩ := (Set.toFinite Z).isCompact.exists_infDist_eq_dist hz x
  exact ⟨⟨z, h⟩, he⟩

namespace Row

variable [Finite V] (P : Row Z h)

/-- The variation condition tested at one fixed nearest terminal `z`
captures every row that can vary at the ordered pair. -/
lemma varies (z : Z) (hz : infDist x Z = dist x z) (hne : P.g x ≠ P.g y) :
    ∃ u : Z, dist (z : V) u ≤ 16 * radius Z x y ∧ P.bit z ≠ P.bit u := by
  by_contra! flat
  obtain ⟨p, hp⟩ := nearest (show Z.Nonempty from ⟨z, z.property⟩) y
  have hx : dist x z ≤ radius Z x y := by
    rw [← hz]
    exact le_max_of_le_right (le_max_left _ _)
  have hy : dist y p ≤ radius Z x y := by
    rw [← hp]
    exact le_max_of_le_right (le_max_right _ _)
  have hd : dist x y ≤ radius Z x y := le_max_left _ _
  have h₁ : dist (z : V) x ≤ 2 * radius Z x y := by
    rw [dist_comm]
    linarith only [hx, dist_nonneg (x := x) (y := (z : V))]
  have h₂ : dist (z : V) y ≤ 2 * radius Z x y := by
    have ht := dist_triangle (z : V) x y
    rw [dist_comm (z : V) x] at ht
    linarith only [hx, hd, ht]
  exact hne ((P.constant z z h₁ hx flat).trans (P.constant z p h₂ hy flat).symm)

/-- For a small denominator use the actual minimizing active terminal
at `x` and inactive terminal at `y`. Their order inequality controls
the height increment even if neither is a nearest terminal. -/
lemma small (hx : P.total x < radius Z x y / 8)
    (hy : P.total y < radius Z x y / 8) :
    radius Z x y ≤ 3 * slack h x y := by
  have hi : dist x (P.i x) < radius Z x y / 6 := by
    linarith only [hx, (P.near x).1]
  have hj : dist y (P.j y) < radius Z x y / 6 := by
    linarith only [hy, (P.near y).2]
  have hxy : radius Z x y ≤ dist x y := by
    have ha := (infDist_le_dist_of_mem (P.i x).property).trans_lt hi
    have hb := (infDist_le_dist_of_mem (P.j y).property).trans_lt hj
    have hr : 0 ≤ radius Z x y :=
      dist_nonneg.trans (le_max_left (dist x y) _)
    have hlt : max (infDist x Z) (infDist y Z) < radius Z x y :=
      max_lt (by linarith only [ha, hr]) (by linarith only [hb, hr])
    exact max_le le_rfl (le_of_not_gt fun h => hlt.ne (max_eq_right h.le).symm)
  have ht := dist_triangle (P.i x : V) x (P.j y)
  rw [dist_comm (P.i x : V) x] at ht
  have hu := dist_triangle x y (P.j y)
  have h₁ := (abs_le.mp (P.lip x (P.i x))).1
  have h₂ := (abs_le.mp (P.lip y (P.j y))).2
  have h₃ := P.gap _ _ (P.i_active x) (P.j_inactive y)
  unfold slack
  linarith only [hi, hj, hxy, ht, hu, h₁, h₂, h₃]

/-- Uniform scaled bound on every positive drop, valid also at a
repeated ambient pair. The common scale lets the next step sum over
the variation event without charging individual terminals. -/
lemma uniform (x y : V) :
    radius Z x y * max (P.g x - P.g y) 0 ≤ 16 * slack h x y := by
  have hs := (slack_bounds P.lip x y).1
  rcases le_or_gt (P.g x) (P.g y) with hle | hg
  · rw [max_eq_right (sub_nonpos.mpr hle), mul_zero]
    exact mul_nonneg (by norm_num) hs
  rw [max_eq_left (sub_nonneg.mpr hg.le)]
  have hp := (sub_pos.mpr hg).le
  obtain ⟨h₁, h₂⟩ := P.loss hg
  rcases lt_or_ge (P.total x) (radius Z x y / 8) with hx | hx
  · rcases lt_or_ge (P.total y) (radius Z x y / 8) with hy | hy
    · have h₃ : P.g x - P.g y ≤ 1 := by
        linarith only [(P.range x).2, (P.range y).1]
      have hr : 0 ≤ radius Z x y := dist_nonneg.trans (le_max_left (dist x y) _)
      linarith only [mul_le_mul_of_nonneg_left h₃ hr, P.small hx hy, hs]
    · linarith only [h₂, mul_le_mul_of_nonneg_right hy hp]
  · linarith only [h₁, mul_le_mul_of_nonneg_right hx hp]

#print axioms radius_pos
#print axioms nearest
#print axioms varies
#print axioms small
#print axioms uniform

end Row
end GNRS.Extend
