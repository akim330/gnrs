import Proofs.Combinatorics.GNRSDrawMixture
import Proofs.Combinatorics.GNRSLocalRows
import Proofs.Combinatorics.SampledExtension

/-!
# Sweeping random functions to cut laws

This implements the finite sweep following `eq:goal` of
`Papers/gnrs-article.tex`, also described in §1 of
`Research/GNRSChangingLengths.md`. For a deterministic function the
existing scalar cut representation gives the absolute differences.
Orient its rows at a minimum. The one-mass at any vertex then equals
its height above that minimum. Averaging the resulting cut laws yields
the exact expected values of both differences simultaneously.
-/

noncomputable section
namespace GNRS
open Assembly Finset

namespace Assembly.Law

variable {V : Type*}

/-- Orienting a law to vanish at a vertex converts the one-mass
at any second vertex to their disagreement. -/
lemma orient_oneMass (L : Law V) (p v : V) : (L.orient p).oneMass v = L.cost v p := by
  change (∑ i : L.Ω, if (L.bit i p ^^ L.bit i v) = true then L.w i else 0) = _
  apply sum_congr rfl
  intro i _
  cases L.bit i p <;> cases L.bit i v <;> simp

/-- Scalar sweep with its one-mass differences, including the empty
and constant cases. -/
theorem scalar_height [Fintype V] (g : V → ℝ) :
    ∃ L : Law V, (∀ v z, L.oneMass v - L.oneMass z = g v - g z) ∧
      ∀ v z, L.cost v z = |g v - g z| := by
  obtain ⟨L, hl⟩ := scalar g
  rcases (univ : Finset V).eq_empty_or_nonempty with he | h
  · exact ⟨L, fun v => False.elim (notMem_empty v (he ▸ mem_univ v)), hl⟩
  obtain ⟨p, _, hp⟩ := exists_min_image univ g h
  have hm (v : V) : (L.orient p).oneMass v = g v - g p := by
    rw [orient_oneMass, hl, abs_of_nonneg (sub_nonneg.mpr (hp v (mem_univ _)))]
  refine ⟨L.orient p, ?_, ?_⟩
  · intro v z
    rw [hm, hm, sub_sub_sub_cancel_right]
  · intro v z
    rw [orient_cost, hl]

/-- Disjoint union of the weighted row tables, using identity maps on
the vertex set. The sum need not be normalized. -/
lemma mixture_oneMass {ι : Type} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (L : ι → Law V) (v : V) :
    (Sampling.mixture w hw (fun _ => id) L).oneMass v = ∑ i, w i * (L i).oneMass v := by
  simp only [oneMass, Sampling.mixture, Function.comp_apply, id_eq,
    mul_sum, mul_ite, mul_zero]
  erw [Fintype.sum_sigma]
  rfl

end Assembly.Law

namespace Draw

variable {V : Type*} [Fintype V] (P : Draw V)

/-- The swept law has both the exact expected height differences and
the exact expected absolute differences for every pair. -/
theorem sweep :
    ∃ L : Law V, (∀ v z, L.oneMass v - L.oneMass z = P.mean v - P.mean z) ∧
      ∀ v z, L.cost v z = P.variation v z := by
  choose L hm hc using fun i => Law.scalar_height (P.f i)
  refine ⟨Sampling.mixture P.w P.pos (fun _ => id) L, ?_, ?_⟩
  · intro v z
    rw [Law.mixture_oneMass, Law.mixture_oneMass, mean, mean,
      ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [← mul_sub, hm, mul_sub]
  · intro v z
    rw [Sampling.cost_mixture, variation_eq]
    exact sum_congr rfl fun i _ => congrArg (fun d => P.w i * d) (hc i v z)

#print axioms Law.orient_oneMass
#print axioms Law.scalar_height
#print axioms Law.mixture_oneMass
#print axioms sweep

end Draw
end GNRS
