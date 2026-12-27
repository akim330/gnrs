import Proofs.Combinatorics.GNRSExtendRanges
import Proofs.Combinatorics.GNRSExtendPaths

/-!
# Combining the three ranges of localization

For the third range of `lem:loc` in `Papers/gnrs-article.tex`, move
each endpoint to a nearest terminal. The upper bound controls this
move and the terminal lower bound supplies the remaining distance.
The three laws can then be averaged because they agree on the
prescribed one-mass differences.
-/

noncomputable section
namespace GNRS.Extend
open Assembly Metric

variable {V : Type*} [MetricSpace V] {h ρ : V → ℝ} {Z : Set V}
  {γ a b c η τ : ℝ}

/-- The terminal law detects a pair when both endpoints are close
to the terminal set relative to their separation. -/
theorem terminal_range [Finite V] (hz : Z.Nonempty) (hg : 0 < γ) (hu : γ ≤ 1)
    (ambient : Ambient dist Z h γ) :
    ∃ M : Law V, (∀ x y, M.oneMass x - M.oneMass y = h x - h y) ∧
      (∀ x y, M.cost x y ≤ dist x y) ∧
      ∀ x y, infDist x Z ≤ γ / 8 * dist x y → infDist y Z ≤ γ / 8 * dist x y →
        γ / 2 * dist x y ≤ M.cost x y := by
  obtain ⟨M, hm, hd, hl⟩ := ambient
  refine ⟨M, hm, hd, ?_⟩
  intro x y hx hy
  obtain ⟨z, hz⟩ := nearest hz x
  obtain ⟨w, hw⟩ := nearest (show Z.Nonempty from ⟨z, z.property⟩) y
  rw [hz] at hx
  rw [hw] at hy
  have move : dist x y ≤ dist x z + dist (z : V) w + dist y w := by
    have ht := dist_triangle x (w : V) y
    rw [dist_comm (w : V) y] at ht
    linarith only [ht, dist_triangle x (z : V) w]
  have pay : M.cost z w ≤ dist x z + M.cost x y + dist y w := by
    have hz' := hd z x
    rw [dist_comm] at hz'
    linarith only [hz', hd y w, M.triangle z x w, M.triangle x y w]
  have h₁ := mul_le_of_le_one_left (dist_nonneg (x := x) (y := (z : V))) hu
  have h₂ := mul_le_of_le_one_left (dist_nonneg (x := y) (y := (w : V))) hu
  linarith only [mul_le_mul_of_nonneg_left move hg.le, pay, h₁, h₂, hx, hy,
    hl z z.property w w.property]

/-- Check the first two ranges at one endpoint. If neither succeeds
there, the endpoint must be close enough to use the terminal law. -/
lemma first_two (A B : Law V)
    (ha : ∀ x y, dist x y ≤ τ * ρ x → a * dist x y ≤ A.cost x y)
    (hb : ∀ x y, η * dist x y ≤ ρ x → τ * ρ x ≤ dist x y → b * dist x y ≤ B.cost x y)
    (x y : V) :
    min a b * dist x y ≤ A.cost x y + B.cost x y ∨ ρ x ≤ η * dist x y := by
  rcases le_total (dist x y) (τ * ρ x) with h | h
  · left
    exact ((mul_le_mul_of_nonneg_right (min_le_left _ _) dist_nonneg).trans
      (ha x y h)).trans (le_add_of_nonneg_right (B.nonneg _ _))
  rcases le_total (η * dist x y) (ρ x) with he | he
  · left
    exact ((mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg).trans
      (hb x y he h)).trans (le_add_of_nonneg_left (A.nonneg _ _))
  · exact Or.inr he

/-- A successful law at either orientation of the pair suffices for
a lower bound on the sum of all three costs. -/
lemma three (A B C : Law V)
    (ha : ∀ x y, dist x y ≤ τ * ρ x → a * dist x y ≤ A.cost x y)
    (hb : ∀ x y, η * dist x y ≤ ρ x → τ * ρ x ≤ dist x y → b * dist x y ≤ B.cost x y)
    (hc : ∀ x y, ρ x ≤ η * dist x y → ρ y ≤ η * dist x y → c * dist x y ≤ C.cost x y)
    (x y : V) :
    min (min a b) c * dist x y ≤ A.cost x y + B.cost x y + C.cost x y := by
  have pay (h : min a b * dist x y ≤ A.cost x y + B.cost x y) :
      min (min a b) c * dist x y ≤ A.cost x y + B.cost x y + C.cost x y :=
    ((mul_le_mul_of_nonneg_right (min_le_left _ _) dist_nonneg).trans h).trans
      (le_add_of_nonneg_right (C.nonneg _ _))
  rcases first_two A B ha hb x y with h | hx
  · exact pay h
  have hy := first_two A B ha hb y x
  rw [dist_comm y x, A.symm y x, B.symm y x] at hy
  rcases hy with h | hy
  · exact pay h
  exact ((mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg).trans
    (hc x y hx hy)).trans (le_add_of_nonneg_left (add_nonneg (A.nonneg _ _) (B.nonneg _ _)))

/-- Average three nonexpanding laws, with the exact resulting cost. -/
theorem thirds (A B C : Law V)
    (ha : ∀ x y, A.oneMass x - A.oneMass y = h x - h y)
    (hb : ∀ x y, B.oneMass x - B.oneMass y = h x - h y)
    (hc : ∀ x y, C.oneMass x - C.oneMass y = h x - h y)
    (ua : ∀ x y, A.cost x y ≤ dist x y)
    (ub : ∀ x y, B.cost x y ≤ dist x y)
    (uc : ∀ x y, C.cost x y ≤ dist x y) :
    ∃ M : Law V, (∀ x y, M.oneMass x - M.oneMass y = h x - h y) ∧
      (∀ x y, M.cost x y ≤ dist x y) ∧
      ∀ x y, M.cost x y = (A.cost x y + B.cost x y + C.cost x y) / 3 := by
  refine ⟨((A.plus B).plus C).scale (1 / 3) (by norm_num), ?_, ?_, ?_⟩
  · intro x y
    simp only [Law.scale_oneMass, Law.plus_oneMass]
    linarith only [ha x y, hb x y, hc x y]
  · intro x y
    rw [Law.scale_cost, Law.plus_cost, Law.plus_cost]
    linarith only [ua x y, ub x y, uc x y]
  · intro x y
    rw [Law.scale_cost, Law.plus_cost, Law.plus_cost, one_div, inv_mul_eq_div]

#print axioms terminal_range
#print axioms first_two
#print axioms three
#print axioms thirds

end GNRS.Extend
