import Proofs.Combinatorics.GNRSWidthAvoidRun

/-!
# Multiscale separator noise with real coefficients

Use the launch coefficient and the dyadic bump coefficients of
`GNRSAssemblyScheduleBumps` in the separator trial of `sub:widthsep`
in `Papers/gnrs-article.tex`. Allow arbitrary real coefficients here
so the mesh can be fixed by the marker count. Only unit-interval
coefficients occur in the actual samples.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width.Avoid
open Assembly Schedule Finset

variable {X : Type*} [PseudoMetricSpace X] [Fintype X]
  {J : Finset ℤ} {τ p : ℝ} {r : X → ℝ} {x : X} {B : Set X}

/-- One coefficient for launch distance, one per possible dyadic
part. The launch coefficient is translated to the interval `[1,2]`. -/
def scalar (r : X → ℝ) (label : ℤ → X → X) (τ : ℝ) (w : Schedule.Index X J → ℝ) (x : X) :=
  r x + ∑ i : Schedule.Index X J, slope r label τ x i * w i

theorem scalar_eq (r : X → ℝ) (label : ℤ → X → X) (τ : ℝ)
    (w : Schedule.Index X J → ℝ) (x : X) :
    scalar r label τ w x = (1 + w none) * r x +
      ∑ z : J, bump r (label z.val) x τ (2^z.val) x *
        w (some (z,Fintype.equivFin X (label z.val x))) := by
  rw [scalar,Fintype.sum_option,Fintype.sum_prod_type]
  simp only [slope,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  ring

/-- A single resampled coordinate affects the scalar by exactly its
coefficient times the change of sample. -/
theorem scalar_step (r : X → ℝ) (label : ℤ → X → X) (τ : ℝ)
    (w : Schedule.Index X J → ℝ) (i : Schedule.Index X J) (x : X) (u t : ℝ) :
    scalar r label τ (Function.update w i u) x -
      scalar r label τ (Function.update w i t) x = slope r label τ x i * (u-t) := by
  rw [scalar,scalar,add_sub_add_left_eq_sub,← sum_sub_distrib]
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · rw [Function.update_self,Function.update_self,mul_sub]
  · intro j _ ne
    rw [Function.update_of_ne ne,Function.update_of_ne ne,sub_self]

theorem scalar_zero (hx : r x = 0) (label : ℤ → X → X) (hτ : 0 ≤ τ)
    (w : Schedule.Index X J → ℝ) : scalar r label τ w x = 0 := by
  rw [scalar_eq,hx,mul_zero,zero_add]
  refine sum_eq_zero fun z _ => mul_eq_zero_of_left (bump_off _ hτ ?_) _
  intro hz
  have lo := (mem_filter.mp hz).2.1
  rw [hx] at lo
  exact lo.not_ge (by positivity)

/-- All realized separator fields obey the Lipschitz and anchoring
bounds before the station tests are performed. -/
theorem scalar_free (hb : B.Nonempty) (zero : ∀ x ∈ B, r x = 0)
    (nn : ∀ x, 0 ≤ r x) (lip : ∀ x y, |r x-r y| ≤ dist x y)
    (label : ℤ → X → X) (hτ : 0 ≤ τ)
    {w : Schedule.Index X J → ℝ} (unit : ∀ i, w i ∈ Set.Icc (0:ℝ) 1) :
    Free dist B (scalar r label τ w) := by
  obtain ⟨z,hz⟩ := hb
  refine ⟨fun x hx => scalar_zero (zero x hx) label hτ w,
    ⟨z,scalar_zero (zero z hz) label hτ w⟩, ?_, ?_⟩
  · intro x
    rw [scalar_eq]
    exact add_nonneg (mul_nonneg (add_nonneg zero_le_one (unit _).1) (nn _))
      (sum_nonneg fun _ _ => mul_nonneg (bump_nonneg _ _ _ _ hτ (by positivity)) (unit _).1)
  intro x y
  let c (z : J) (i : X) := w (some (z,Fintype.equivFin X i))
  have sum := bumps_lip J lip label hτ c (fun _ _ => (unit _).1)
    (fun _ _ => (unit _).2) x y
  obtain ⟨lo,hi⟩ := unit none
  have head : |(1 + w none) * r x - (1 + w none) * r y| ≤ 2 * dist x y := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1 + w none)]
    exact mul_le_mul (by linarith only [hi]) (lip x y) (abs_nonneg _) (by norm_num)
  rw [scalar_eq,scalar_eq,add_sub_add_comm]
  apply (abs_add_le ..).trans
  exact (add_le_add head sum).trans (by linarith)

variable {label : ℤ → X → X} {z : J}

/-- The padded coefficient at the scale selected by `r x` has large
amplitude at `x` and vanishes outside a small ball. -/
theorem coefficient (hτ : 0 < τ) (small : τ ≤ 1) (hp : 0 < p) (hp' : p ≤ 1/8)
    (lo : 2^z.val ≤ r x) (hi : r x < 2*2^z.val)
    (parts : Parts dist (τ*2^z.val) (label z.val))
    (pad : Padded dist p (τ*2^z.val) x (label z.val)) :
    ∃ i : Schedule.Index X J, p*τ/12 * r x ≤ slope r label τ x i ∧
      slope r label τ x i ≤ r x ∧ ∀ y, τ*r x < dist x y → slope r label τ y i = 0 := by
  refine ⟨some (z, Fintype.equivFin X (label z.val x)), ?_, ?_, ?_⟩
  · rw [slope, ite_eq_left rfl]
    exact (bump_spec hτ.le small hp.le hp' lo hi parts pad).1
  · rw [slope, ite_eq_left rfl, bump, div_le_iff₀ (by norm_num : (0:ℝ)<6)]
    have pos : 0 ≤ r x := (by positivity : (0:ℝ) ≤ 2^z.val).trans lo
    apply (min_le_right ..).trans
    apply (min_le_left ..).trans
    exact max_le (by positivity) (by linarith only [pos,show 0 ≤ (2:ℝ)^z.val by positivity])
  intro y far
  have ne : Fintype.equivFin X (label z.val y) ≠ Fintype.equivFin X (label z.val x) := by
    intro eq
    exact far.not_ge ((parts x y ((Fintype.equivFin X).injective eq).symm).trans
      (mul_le_mul_of_nonneg_left lo hτ.le))
  rw [slope,ite_eq_right ne]

#print axioms scalar_eq
#print axioms scalar_step
#print axioms scalar_zero
#print axioms scalar_free
#print axioms coefficient

end GNRS.Width.Avoid
