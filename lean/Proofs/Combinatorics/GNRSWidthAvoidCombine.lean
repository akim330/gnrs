import Proofs.Combinatorics.GNRSWidthRestriction
import Proofs.Combinatorics.GNRSAssemblyCombine

/-!
# Combining separator and common-bag laws

Completion of `thm:width` in `Papers/gnrs-article.tex` from the two
geometric estimates on one display. Use the common-ancestor witnesses
from assembly, paying for movement at the width upper constant. Average
at the level of the display to keep the implication checks row-wise
and to use the same bracket proof for variation on every ball.
-/

noncomputable section
namespace GNRS.Width
open SimpleGraph Problem Assembly

/-- Loss from moving both endpoints and then averaging two laws. -/
def combinedFactor (k : ℕ) (c C : ℝ) := c / (2 * max 1 (2*(c+upper k)*C))

theorem combinedFactor_pos (k : ℕ) {c : ℝ} (hc : 0 < c) (C : ℝ) :
    0 < combinedFactor k c C := by
  unfold combinedFactor
  positivity

namespace Display

variable {V : Type*} {G : SimpleGraph V} {n k : ℕ} {l : V → V → ℝ}
  {T : Decomposition G n} {a c C : ℝ} {h : V → ℝ} (P : Display T l h k a)
  {L E : Law P.X}

theorem half (hl : P.Compatible L) (he : P.Compatible E) :
    P.Compatible ((L.plus E).scale (1/2) (by norm_num)) := by
  constructor
  · intro x y
    rw [Law.scale_oneMass,Law.scale_oneMass,Law.plus_oneMass,Law.plus_oneMass]
    linarith only [hl.diff x y, he.diff x y]
  rintro (i|i) pos
  · change 0 < 1/2 * L.w i at pos
    exact hl.guarded i (by linarith only [pos])
  · change 0 < 1/2 * E.w i at pos
    exact he.guarded i (by linarith only [pos])

variable [Fintype V]

/-- The two nearest representatives lie in one common bag. Charge
their displacement once in the original metric and once in the
common-bag law, whose upper bound is `upper k`. -/
theorem move (hc : 0 ≤ c) (hC : 0 ≤ C) (hl : P.Compatible L)
    (direct : ∀ i, ∀ x ∈ T.bag i, ∀ y ∈ T.bag i,
      c * distance G l x y ≤ L.cost (.inl x) (.inl y))
    (sep : T.Separates (distance G l) (P.restrict E) C) (x y : V) :
    c * distance G l x y ≤ L.cost (.inl x) (.inl y) +
      2*(c+upper k)*C * E.cost (.inl x) (.inl y) := by
  obtain ⟨i,u,hu,v,hv,dx,dy⟩ :=
    Decomposition.representatives sep (P.hl.dist_zero P.gc) hC x y
  have path : distance G l x y ≤ distance G l x u + distance G l u v + distance G l y v := by
    rw [P.hl.dist_symm P.gc y v]
    exact (P.hl.triangle P.gc x v y).trans (add_le_add_left (P.hl.triangle P.gc x u v) _)
  let F := P.restrict L
  have charge : F.cost u v ≤ upper k * distance G l x u + F.cost x y +
      upper k * distance G l y v := by
    rw [P.hl.dist_symm P.gc x u]
    exact (F.triangle u y v).trans (add_le_add
      ((F.triangle u x y).trans (add_le_add_left (P.upper_cost hl u x) _)) (P.upper_cost hl y v))
  change c * distance G l x y ≤ F.cost x y + 2*(c+upper k)*C * (P.restrict E).cost x y
  have localBound : c * distance G l u v ≤ F.cost u v := direct i u hu v hv
  linarith only [mul_le_mul_of_nonneg_left path hc, localBound, charge,
    mul_le_mul_of_nonneg_left (add_le_add dx dy) (add_nonneg hc (upper_pos k).le)]

/-- Average before restricting to the true vertices. -/
theorem mix (hc : 0 ≤ c) (hC : 0 ≤ C) (hl : P.Compatible L) (he : P.Compatible E)
    (direct : ∀ i, ∀ x ∈ T.bag i, ∀ y ∈ T.bag i,
      c * distance G l x y ≤ L.cost (.inl x) (.inl y))
    (sep : T.Separates (distance G l) (P.restrict E) C) :
    Extend.WidthLaw (distance G l) h a (combinedFactor k c C) (upper k) := by
  apply P.widthLaw (P.half hl he)
  intro x y
  let D := max 1 (2*(c+upper k)*C)
  have hd : 0 < D := lt_max_of_lt_left zero_lt_one
  have one := le_mul_of_one_le_left (L.nonneg (.inl x) (.inl y)) (le_max_left (1:ℝ)
    (2*(c+upper k)*C))
  have two := mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) (2*(c+upper k)*C))
    (E.nonneg (.inl x) (.inl y))
  rw [Law.scale_cost,Law.plus_cost,combinedFactor,div_mul_eq_mul_div,
    div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hd)]
  linarith only [P.move hc hC hl direct sep x y,one,two]

end Display

#print axioms combinedFactor_pos
#print axioms Display.half
#print axioms Display.move
#print axioms Display.mix

end GNRS.Width
