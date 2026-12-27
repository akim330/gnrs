import Proofs.Combinatorics.GNRSDrawSum
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Adding a controlled sum of perturbations to a height

See `eq:planarf` in §6 of `Papers/gnrs-article.tex`.

For (21) of `Research/GNRSChangingLengths.md`, a one-sided variation
bound on each summand and a common edge budget suffice for pointwise
monotonicity. A lower bound at one index survives the independent sum,
its positive rescaling and the addition of the prescribed height.
-/

noncomputable section
namespace GNRS.Draw
open SimpleGraph Finset

variable {V ι : Type*} (P : Draw V) (h : V → ℝ) (χ : ℝ)

/-- Add a rescaled random perturbation to a specified deterministic
height. The same scalar is used on every row. -/
def affine : Draw V := { P with f := fun i v => h v + χ * P.f i v }

lemma affine_mean (v : V) : (P.affine h χ).mean v = h v + χ * P.mean v := by
  change (∑ i : P.Ω, P.w i * (h v + χ * P.f i v)) = _
  simp only [mean, mul_add, sum_add_distrib, ← sum_mul, P.total, one_mul]
  rw [mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

/-- Divide the shift by the same positive scalar as the absolute
difference. A lower bound uniform in the shift can then be reused. -/
lemma affine_spread (hχ : 0 < χ) (v z : V) (t : ℝ) :
    (P.affine h χ).spread v z t = χ * P.spread v z ((t + (h v - h z)) / χ) := by
  change (∑ i : P.Ω, P.w i *
    |t + (h v + χ * P.f i v - (h z + χ * P.f i z))|) = _
  rw [spread, mul_sum]
  apply sum_congr rfl
  intro i _
  have eq : t + (h v + χ * P.f i v - (h z + χ * P.f i z)) =
      χ * ((t + (h v - h z)) / χ + (P.f i v - P.f i z)) := by
    rw [mul_add χ, mul_div_cancel₀ _ hχ.ne']
    ring
  rw [eq, abs_mul, abs_of_pos hχ, mul_left_comm]

lemma affine_gain (hχ : 0 < χ) {v z : V} {d : ℝ} (hp : P.Gain v z d) :
    (P.affine h χ).Gain v z (χ * d) := by
  intro t
  rw [P.affine_spread h χ hχ]
  exact mul_le_mul_of_nonneg_left (hp _) hχ.le

/-- Combine an arbitrary finite family of centered perturbations. The
termwise bound only controls downward motion in the uphill orientation.
The budget is expressed directly at the desired normalization. -/
theorem ascend (G : SimpleGraph V) (h : V → ℝ) (s : Finset ι)
    (P : ι → Draw V) (d : ι → V → V → ℝ) {χ : ℝ} (hχ : 0 < χ)
    (center : ∀ i ∈ s, ∀ v, (P i).mean v = 0)
    (step : ∀ i ∈ s, ∀ v z, G.Adj v z → h v < h z →
      ∀ r, (P i).f r v - (P i).f r z ≤ d i v z)
    (budget : ∀ v z, G.Adj v z → h v < h z → χ * ∑ i ∈ s, d i v z ≤ h z - h v) :
    ∃ Q : Draw V, (∀ v, Q.mean v = h v) ∧
      (∀ v z, G.Adj v z → h v < h z → ∀ r, Q.f r v ≤ Q.f r z) ∧
      ∀ i ∈ s, ∀ v z b, (P i).Gain v z b → Q.Gain v z (χ * b) := by
  obtain ⟨S, hs⟩ := independent_sum s P
  refine ⟨S.affine h χ, ?_, ?_, ?_⟩
  · intro v
    rw [affine_mean, hs.mean, sum_eq_zero (fun i hi => center i hi v), mul_zero, add_zero]
  · intro v z e up r
    have hd := hs.bound (fun i => d i v z) (fun i hi => step i hi v z e up) r
    have hu := (mul_le_mul_of_nonneg_left hd hχ.le).trans (budget v z e up)
    change h v + χ * S.f r v ≤ h z + χ * S.f r z
    linarith only [hu]
  · intro i hi v z b hb
    exact S.affine_gain h χ hχ (hs.gain i hi hb)

#print axioms affine_mean
#print axioms affine_spread
#print axioms affine_gain
#print axioms ascend

end GNRS.Draw
