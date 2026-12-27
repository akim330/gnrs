import Proofs.Combinatorics.GNRSWidthComparison

/-!
# Localization of every strict reversal

There is a shortcut in the slot selection argument. Once the gap
between unperturbed levels is at most `3 ℓ D`, the grid separation
already forces one point to have small scale. The other point, if
large, is in one interval around the opposite anchor. The interval
count controls that set without first comparing anchor heights.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset

variable {V : Type*} {A B : Set V} {π : V → V} {D : V → V → ℝ}
  {H R U W : V → ℝ} {p q v w : V} {k m n : ℕ}
  {M β φ ℓ η : ℝ}

/-- Numerical hypotheses for choosing the slot records. The
parameter `φ` absorbs the scale of the common marker grid. -/
structure Resolution (M β φ ℓ η : ℝ) (n : ℕ) : Prop where
  cover : 1 ≤ M
  spacing : 0 < β
  large : 1 ≤ φ
  factor : 3 * M ≤ φ * β
  pos : 0 < ℓ
  small : 100 * φ * ℓ ≤ 1
  tol : 0 < η
  precision : 200 * φ * ℓ ^ 2 ≤ η
  range : 10000 * φ * ℓ / η ≤ 2 ^ n

theorem Resolution.unit (P : Resolution M β φ ℓ η n) : ℓ ≤ 1 := by
  linarith only [P.small, P.pos, mul_le_mul_of_nonneg_right P.large P.pos.le]

/-- Only the elementary metric laws of the extended set enter
this part of the comparison. -/
structure Distances (D : V → V → ℝ) : Prop where
  zero : ∀ p, D p p = 0
  nonneg : ∀ p q, 0 ≤ D p q
  comm : ∀ p q, D p q = D q p
  triangle : ∀ p q r, D p r ≤ D p q + D q r

namespace Station

variable (S : Station D H R A B π k m M β) (P : Resolution M β φ ℓ η n) (d : Distances D)
include S P d

/-- The two pendant corrections are controlled by the projected
distance and the unperturbed level gap. -/
theorem projected (hp : p ∈ B) (hq : q ∈ B) (ne : p ≠ q) :
    D p q ≤ 2 * D (π p) (π q) + 4 * φ * |H p - H q| := by
  have g := abs_nonneg (H p - H q)
  have lip := S.lip _ (S.anchor _ hp) _ (S.anchor _ hq)
  have near : D p q ≤ D (π p) (π q) + 2 * M * R p + 2 * M * R q := by
    have e := S.close q hq
    rw [d.comm] at e
    linarith only [S.close p hp, e, d.triangle p (π p) q,
      d.triangle (π p) (π q) q]
  have apart := mul_le_mul_of_nonneg_left (S.apart _ hp _ hq ne)
    (show 0 ≤ φ by linarith only [P.large])
  have factor := mul_le_mul_of_nonneg_right P.factor
    (le_min (S.nonneg hp) (S.nonneg hq))
  have big := mul_le_mul_of_nonneg_right P.large g
  have dist := d.nonneg (π p) (π q)
  rcases le_total (R p) (R q) with le | le
  · rw [min_eq_left le] at apart factor
    have a := abs_sub_le (H q) (H p) (H (π q))
    rw [abs_sub_comm (H q) (H p)] at a
    linarith only [near, apart, factor, big, g, dist, lip, a,
      abs_sub_le (H p) (H (π p)) (H (π q)), (S.offset _ hp).2, (S.offset _ hq).1]
  · rw [min_eq_right le] at apart factor
    have a := abs_sub_le (H q) (H (π q)) (H (π p))
    rw [abs_sub_comm (H (π q)) (H (π p))] at a
    linarith only [near, apart, factor, big, g, dist, lip, a,
      abs_sub_le (H p) (H q) (H (π p)), (S.offset _ hp).1, (S.offset _ hq).2]

/-- A strict reversal forces a positive anchor distance and a
small gap. The slack in the numerical bound is kept explicit. -/
theorem reversal (hu : Field B D H U ℓ) (hw : Field B D H W ℓ)
    (hp : p ∈ B) (hq : q ∈ B) (up : U q < U p) (down : W p < W q) :
    0 < D (π p) (π q) ∧ |H p - H q| ≤ 3 * ℓ * D (π p) (π q) := by
  have ne : p ≠ q := by rintro rfl; exact (lt_irrefl _ up)
  have g : |H p - H q| < ℓ * D p q := by
    rw [abs_lt]
    constructor <;> linarith only [up, down, (abs_le.mp (hu p hp q hq)).2,
      (abs_le.mp (hw p hp q hq)).1]
  have price := mul_le_mul_of_nonneg_left (S.projected P d hp hq ne) P.pos.le
  have small := mul_le_mul_of_nonneg_right P.small (abs_nonneg (H p - H q))
  have pos : 0 < ℓ * D (π p) (π q) := by
    linarith only [g, price, small, abs_nonneg (H p - H q)]
  exact ⟨pos_of_mul_pos_right pos P.pos.le, by linarith only [g, price, small, pos]⟩

#print axioms Resolution
#print axioms Resolution.unit
#print axioms Distances
#print axioms projected
#print axioms reversal

end Station
end GNRS.Width
