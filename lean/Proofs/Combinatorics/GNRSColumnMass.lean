import Proofs.Combinatorics.GNRSColumnRows

/-!
# Directed events in the finite component law

Two singleton events give the height difference and the cost. For the
directed variation assertion we use a single set of targets, even when
the radius is zero. See §3.2 of `Papers/gnrs-article.tex`.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.System
open MeasureTheory Trace Assembly Finset

variable {V Ω : Type*} [MeasurableSpace Ω] [Fintype V] (A : System V Ω)

/-- The directed disagreement mass in a single orientation. -/
def drop (x y : V) : ℝ := A.μ.real (A.loss x {y})

/-- Each of the two components counts when both endpoints are active
and disconnected. The signed difference then vanishes. -/
theorem pair (x y : V) (hxy : A.μ (A.loss x {y}) ≠ ⊤) (hyx : A.μ (A.loss y {x}) ≠ ⊤) :
    A.law.oneMass x - A.law.oneMass y = A.drop x y - A.drop y x ∧
    A.law.cost x y = A.drop x y + A.drop y x := by
  unfold drop Law.oneMass Law.cost
  rw [← A.law_loss x _ hxy, ← A.law_loss y _ hyx]
  simp only [Set.mem_singleton_iff, exists_eq_left, ← sum_sub_distrib, ← sum_add_distrib]
  constructor <;> refine sum_congr rfl fun i _ => ?_ <;>
    cases A.law.bit i x <;> cases A.law.bit i y <;> simp

/-- A single measure bound for the union implies exactly the requested
directed variation statement for finite rows. -/
theorem variation (d : V → V → ℝ) (H : V → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (bound : ∀ x r, 0 ≤ r →
      A.μ (A.loss x {y | d x y + H x - H y ≤ r}) ≤ ENNReal.ofReal (K * r)) :
    DirectedVariation A.law d H Set.univ K := by
  intro x _ r hr
  have h := bound x r hr
  have hf := ne_of_lt (h.trans_lt ENNReal.ofReal_lt_top)
  have hr' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (mul_nonneg hK hr)] at hr'
  refine le_trans ?_ hr'
  rw [← measureReal_def, ← A.law_loss x _ hf]
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, and_comm]

#print axioms pair
#print axioms variation

end GNRS.Column.System
