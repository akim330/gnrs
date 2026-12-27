import Proofs.Combinatorics.GNRSExtendData
import Mathlib.Data.Int.Interval

/-!
# Geometry of a recording station

In §9 of `Papers/gnrs-article.tex` the true anchor set `A` has size at
most `k`, whereas the enlarged station `B` can be arbitrarily large.
The marker scales are dyadic. True points have scale zero. The metric
`D` and the unperturbed levels `H` on the extended set are separate
data since the levels on the pendant leaves need not be Lipschitz.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Finset

variable {X : Type*}

/-- Conditions on a station needed by the simultaneous slot selection
and station comparison. The parameter called `A` in the article is
`100*M` here. The factor `m` bounds each positive scale at each anchor. -/
structure Station (D : X → X → ℝ) (H R : X → ℝ) (A B : Set X) (π : X → X)
    (k m : ℕ) (M b : ℝ) : Prop where
  size : A.ncard ≤ k
  sub : A ⊆ B
  anchor : ∀ p ∈ B, π p ∈ A
  fixes : ∀ p ∈ A, π p = p
  zero : ∀ p ∈ A, R p = 0
  dyadic : ∀ p ∈ B, p ∉ A → ∃ j : ℤ, R p = (2 : ℝ) ^ j
  project : ∀ p ∈ B, ∀ q ∈ B, D (π p) (π q) ≤ D p q
  close : ∀ p ∈ B, D p (π p) ≤ 2 * M * R p
  lip : ∀ p ∈ A, ∀ q ∈ A, |H p - H q| ≤ D p q
  offset : ∀ p ∈ B, 90 * M * R p ≤ |H p - H (π p)| ∧ |H p - H (π p)| ≤ 210 * M * R p
  apart : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → b * min (R p) (R q) ≤ |H p - H q|
  count : ∀ v ∈ A, ∀ r : ℝ, 0 < r → {p | p ∈ B ∧ π p = v ∧ R p = r}.ncard ≤ m

variable {D : X → X → ℝ} {H R : X → ℝ} {A B : Set X} {π : X → X}
  {k m : ℕ} {M b : ℝ} {p q : X} {F : X → ℝ} {L : ℝ}

namespace Station

variable (S : Station D H R A B π k m M b)
include S

theorem pos (hp : p ∈ B) (ha : p ∉ A) : 0 < R p := by
  obtain ⟨i, hi⟩ := S.dyadic _ hp ha
  rw [hi]
  positivity

theorem nonneg (hp : p ∈ B) : 0 ≤ R p := by
  by_cases ha : p ∈ A
  · exact (S.zero p ha).symm.le
  · exact (S.pos hp ha).le

/-- The displayed levels after a small field is added retain the
signed-offset magnitude bounds used for counting and avoidance. -/
theorem perturbed (hM : 0 ≤ M) (hL : 0 ≤ L) (tiny : L ≤ 1)
    (field : ∀ p ∈ B, ∀ q ∈ B, |F p - F q| ≤ L * D p q) (hp : p ∈ B) :
    50 * M * R p ≤ |(H p + F p) - (H (π p) + F (π p))| ∧
      |(H p + F p) - (H (π p) + F (π p))| ≤ 300 * M * R p := by
  have pos := mul_nonneg hM (S.nonneg hp)
  have e := (field p hp _ (S.sub (S.anchor _ hp))).trans
    (mul_le_mul_of_nonneg_left (S.close p hp) hL)
  have err : |F p - F (π p)| ≤ 2 * M * R p :=
    e.trans (mul_le_of_le_one_left (by linarith only [pos]) tiny)
  obtain ⟨lo, hi⟩ := S.offset p hp
  rw [add_sub_add_comm]
  constructor
  · have triangle := abs_sub_le (H p - H (π p)) (-(F p - F (π p))) 0
    rw [sub_zero, sub_neg_eq_add, sub_zero, abs_neg] at triangle
    linarith only [triangle,
      lo, err, pos]
  · linarith only [abs_add_le (H p - H (π p)) (F p - F (π p)), hi, err, pos]

end Station

#print axioms Station
#print axioms Station.pos
#print axioms Station.nonneg
#print axioms Station.perturbed

end GNRS.Width
