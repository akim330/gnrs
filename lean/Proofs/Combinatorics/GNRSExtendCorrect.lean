import Proofs.Combinatorics.GNRSDrawSweep
import Proofs.Combinatorics.GNRSMarkedDrop
import Proofs.Combinatorics.GNRSTightScale
import Proofs.Combinatorics.RadialEdge

/-!
# Correcting a preliminary law to realize a prescribed height

Use the finite scalar sweep to prove `eq:paired` and `eq:correct`
in §2 of `Papers/gnrs-article.tex`. The cost paid by the extra
sweep is exactly the absolute error in the one-mass difference.
The two sides of this absolute value give the two ordered drop
inequalities. These are used for erosion and directed extension.
-/

noncomputable section
namespace GNRS.Assembly.Law
open Finset

variable {V : Type*} (L M : Law V)

/-- Concatenating row tables adds the one-masses at each point. -/
lemma plus_oneMass (v : V) : (L.plus M).oneMass v = L.oneMass v + M.oneMass v :=
  RadialEdge.level_plus L M v

/-- The common active rows cancel in the difference. -/
lemma drop_sub (x y : V) :
    L.dropMass x y - L.dropMass y x = L.oneMass x - L.oneMass y := by
  unfold dropMass oneMass
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  cases L.bit i x <;> cases L.bit i y <;> simp

/-- Twice the mass of a directed drop equals the symmetric cost
plus the one-mass difference. -/
lemma drop_twice (x y : V) :
    2 * L.dropMass x y = L.cost x y + (L.oneMass x - L.oneMass y) := by
  linarith only [L.drop_add x y, L.drop_sub x y]

variable [Fintype V]

/-- Correct the height by one scalar sweep. -/
theorem correct (h : V → ℝ) :
    ∃ M : Law V, (∀ x y, M.oneMass x - M.oneMass y = h x - h y) ∧
      ∀ x y, M.cost x y = L.cost x y + |h x - h y - (L.oneMass x - L.oneMass y)| := by
  obtain ⟨N, hn, hd⟩ := scalar_height (fun x => h x - L.oneMass x)
  refine ⟨L.plus N, ?_, ?_⟩
  · intro x y
    rw [plus_oneMass, plus_oneMass]
    linarith only [hn x y]
  · intro x y
    rw [plus_cost, hd, sub_sub_sub_comm]

/-- Both orders of the directed upper bound suffice to pay for the
correction, while keeping the preliminary distances as lower bounds. -/
theorem correct_dominated (h : V → ℝ) (d : V → V → ℝ)
    (ds : ∀ x y, d x y = d y x)
    (he : ∀ x y, 2 * L.dropMass x y ≤ d x y + h x - h y) :
    ∃ M : Law V, (∀ x y, M.oneMass x - M.oneMass y = h x - h y) ∧
      ∀ x y, L.cost x y ≤ M.cost x y ∧ M.cost x y ≤ d x y := by
  obtain ⟨M, hm, hd⟩ := L.correct h
  refine ⟨M, hm, fun x y => ?_⟩
  rw [hd]
  refine ⟨le_add_of_nonneg_right (abs_nonneg _), ?_⟩
  have h₁ := he x y
  have h₂ := he y x
  rw [drop_twice] at h₁
  rw [drop_twice, L.symm y, ds y] at h₂
  rw [add_comm, ← le_sub_iff_add_le]
  exact abs_le.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩

/-- Average deterministic sweeps with arbitrary nonnegative weights.
The weights need not have total one. -/
theorem weighted_sweep {ι : Type} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (f : ι → V → ℝ) :
    ∃ L : Law V, (∀ x y, L.oneMass x - L.oneMass y = ∑ i, w i * (f i x - f i y)) ∧
      ∀ x y, L.cost x y = ∑ i, w i * |f i x - f i y| := by
  choose N hn hd using fun i => scalar_height (f i)
  refine ⟨Sampling.mixture w hw (fun _ => id) N, ?_, ?_⟩
  · intro x y
    rw [mixture_oneMass, mixture_oneMass, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [← mul_sub, hn]
  · intro x y
    rw [Sampling.cost_mixture]
    exact sum_congr rfl fun i _ => congrArg (fun t => w i * t) (hd i x y)

/-- The two opposite sweeps preserve height and realize the larger
of the prescribed and perturbing absolute differences. -/
theorem paired (h f : V → ℝ) :
    ∃ L : Law V, (∀ x y, L.oneMass x - L.oneMass y = h x - h y) ∧
      ∀ x y, L.cost x y = max |h x - h y| |f x - f y| := by
  obtain ⟨P, hp, hp'⟩ := scalar_height (fun x => h x + f x)
  obtain ⟨Q, hq, hq'⟩ := scalar_height (fun x => h x - f x)
  refine ⟨(P.plus Q).scale (1/2) (by norm_num), ?_, ?_⟩
  · intro x y
    rw [scale_oneMass, scale_oneMass, plus_oneMass, plus_oneMass]
    linarith only [hp x y, hq x y]
  · intro x y
    rw [scale_cost, plus_cost, hp', hq', add_sub_add_comm, sub_sub_sub_comm, one_div,
      inv_mul_eq_div]
    exact (RadialEdge.signed_sweeps _ _ _ (le_max_left _ _) (le_max_right _ _)).1

#print axioms plus_oneMass
#print axioms drop_sub
#print axioms drop_twice
#print axioms correct
#print axioms correct_dominated
#print axioms weighted_sweep
#print axioms paired

end GNRS.Assembly.Law
