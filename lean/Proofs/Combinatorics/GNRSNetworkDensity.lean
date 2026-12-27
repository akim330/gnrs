import Proofs.Combinatorics.GNRSNetwork
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Varying the density on an edge

In §6 of `Research/GNRSChangingLengths.md`, fix the sum `g` of the cutoff
profiles and vary the parameter `t` from zero to the prescribed rate. The
original arclength interval stays fixed, so joint continuity of the density
in the parameter and arclength gives continuous edge lengths.
-/

noncomputable section
namespace GNRS.Trace.Network

variable {X V : Type*} [MetricSpace X] {G : SimpleGraph V}
  (N : Network X V G) (g : C(X, ℝ))

/-- The density at parameter `t` for the fixed profile sum `g`. -/
def discount (t : ℝ) : C(X, ℝ) :=
  ⟨fun x => Real.exp (-t * g x), (continuous_const.mul g.continuous).rexp⟩

/-- Integrate the density along the original parametrization of each edge. -/
def shortened (t : ℝ) : V → V → ℝ := N.length (discount g t)

/-- The density at zero is identically one. The oriented interval integral
recovers the length even on pairs where no edge hypotheses are available. -/
lemma shortened_zero : N.shortened g 0 = N.len := by
  funext v w
  simp [shortened, length, discount, intervalIntegral.integral_const]

/-- The integrand is jointly continuous since the edge path is Lipschitz. -/
lemma shortened_cont (v w : V) (e : G.Adj v w) :
    Continuous fun t => N.shortened g t v w := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t s => discount g t (N.path v w s)) ?_ 0 (N.len v w)
  exact (continuous_fst.neg.mul
    (g.continuous.comp ((N.lip v w e).continuous.comp continuous_snd))).rexp

/-- For a nonnegative profile and rate, the density is at most one
pointwise, so integration can only shorten the edge. -/
lemma shortened_le (hg : ∀ x, 0 ≤ g x) (t : ℝ) (ht : 0 ≤ t) (v w : V)
    (e : G.Adj v w) : N.shortened g t v w ≤ N.len v w := by
  calc
    N.shortened g t v w ≤ ∫ _ in (0 : ℝ)..N.len v w, (1 : ℝ) := by
      refine intervalIntegral.integral_mono (N.pos v w e).le
        (((discount g t).continuous.comp (N.lip v w e).continuous).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) ?_
      exact fun s => Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (hg (N.path v w s)))
    _ = N.len v w := by simp [intervalIntegral.integral_const]

/-- A strictly positive density on a positive-length edge has positive
integral, regardless of the signs of the profile and rate. -/
lemma shortened_pos (t : ℝ) (v w : V) (e : G.Adj v w) : 0 < N.shortened g t v w :=
  intervalIntegral.intervalIntegral_pos_of_pos
    (((discount g t).continuous.comp (N.lip v w e).continuous).intervalIntegrable _ _)
    (fun _ => Real.exp_pos _) (N.pos v w e)

#print axioms shortened_zero
#print axioms shortened_cont
#print axioms shortened_le
#print axioms shortened_pos

end GNRS.Trace.Network
