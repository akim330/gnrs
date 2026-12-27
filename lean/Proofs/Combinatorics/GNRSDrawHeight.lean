import Proofs.Combinatorics.GNRSDrawSweep
import Proofs.Combinatorics.GNRSRealPoints

/-!
# A law of prescribed height on a tight graph

This is the last step from `eq:goal` to `eq:height` in
`Papers/gnrs-article.tex`, corresponding to §§1 and 11 of
`Research/GNRSChangingLengths.md`. Mix the selected and unselected laws
with equal weights and apply the finite sweep. Every uphill edge has
disagreement equal to the increase in the mean, so shortest walks give
the upper bound with constant one.
-/

noncomputable section
namespace GNRS.Draw
open SimpleGraph Problem Trace Assembly Finset

variable {V : Type*} {G : SimpleGraph V} (T : Tight G) (P Q : Draw V)

/-- Fair mixing keeps the mean and each oriented inequality exactly.
The gain from either input remains available at half its original size. -/
theorem two (hp : ∀ v, P.mean v = T.h v) (hq : ∀ v, Q.mean v = T.h v)
    (up : ∀ v z, G.Adj v z → T.h v < T.h z → ∀ r, P.f r v ≤ P.f r z)
    (uq : ∀ v z, G.Adj v z → T.h v < T.h z → ∀ r, Q.f r v ≤ Q.f r z) :
    ∃ M : Draw V, (∀ v, M.mean v = T.h v) ∧
      (∀ v z, G.Adj v z → T.h v < T.h z → ∀ r, M.f r v ≤ M.f r z) ∧
      ∀ v z d, P.Gain v z d ∨ Q.Gain v z d → M.Gain v z (d / 2) := by
  obtain ⟨M, hm, hs, hr⟩ := mixture (univ : Finset Bool) (fun _ => 1 / 2)
    (fun _ _ => by norm_num) (by rw [Fintype.sum_bool]; norm_num)
    (fun b => if b then P else Q)
  refine ⟨M, ?_, ?_, ?_⟩
  · intro v
    rw [hm, Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte, hp, hq]
    ring
  · intro v z e h r
    obtain ⟨b, _, k, hk⟩ := hr r
    rw [hk]
    cases b
    · exact uq v z e h k
    · exact up v z e h k
  · intro v z d h t
    rw [hs, Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases h with h | h
    · linarith only [h t, Q.spread_nonneg v z t]
    · linarith only [h t, P.spread_nonneg v z t]

/-- On any ordered pair with row-by-row increase, absolute differences
average to a difference of expectations. -/
lemma variation_rise (v z : V) (up : ∀ r, P.f r v ≤ P.f r z) :
    P.variation v z = P.mean z - P.mean v := by
  rw [variation_eq, mean, mean, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (up i)), mul_sub]

variable [Fintype V]

/-- Every pair receives its full expected absolute difference. -/
theorem height (hp : ∀ v, P.mean v = T.h v)
    (up : ∀ v z, G.Adj v z → T.h v < T.h z → ∀ r, P.f r v ≤ P.f r z) :
    ∃ L : Law V, (∀ v z, L.oneMass v - L.oneMass z = T.h v - T.h z) ∧
      (∀ v z, L.cost v z ≤ distance G T.len v z) ∧
      ∀ v z, L.cost v z = P.variation v z := by
  obtain ⟨L, hm, hc⟩ := P.sweep
  have he : ∀ v z, G.Adj v z → T.h v < T.h z → L.cost v z = T.len v z := by
    intro v z e h
    rw [hc, P.variation_rise v z (up v z e h), hp, hp, T.rise e h]
  have edge : ∀ v z, G.Adj v z → L.cost v z ≤ T.len v z := by
    intro v z e
    by_cases h : T.h v < T.h z
    · exact (he _ _ e h).le
    · rw [L.symm, T.symm e, he _ _ e.symm (T.down e h)]
  refine ⟨L, ?_, ?_, hc⟩
  · intro v z
    rw [hm, hp, hp]
  · intro v z
    have hl : Lengths G T.len := ⟨T.pos, fun _ _ e => T.symm e⟩
    obtain ⟨p, h⟩ := hl.shortest T.connected v z
    rw [distance_eq h]
    exact along_walk L.cost_self L.triangle edge p

/-- One law suffices for *all* pairs, even when the choice of which
input gives their lower bound varies from pair to pair. -/
theorem height_pair (hp : ∀ v, P.mean v = T.h v) (hq : ∀ v, Q.mean v = T.h v)
    (up : ∀ v z, G.Adj v z → T.h v < T.h z → ∀ r, P.f r v ≤ P.f r z)
    (uq : ∀ v z, G.Adj v z → T.h v < T.h z → ∀ r, Q.f r v ≤ Q.f r z) :
    ∃ L : Law V, (∀ v z, L.oneMass v - L.oneMass z = T.h v - T.h z) ∧
      (∀ v z, L.cost v z ≤ distance G T.len v z) ∧
      ∀ v z d, P.Gain v z d ∨ Q.Gain v z d → d / 2 ≤ L.cost v z := by
  obtain ⟨M, hm, hu, hg⟩ := two T P Q hp hq up uq
  obtain ⟨L, hl, hs, hc⟩ := height T M hm hu
  exact ⟨L, hl, hs, fun v z d h => (hg v z d h).variation.trans_eq (hc v z).symm⟩

#print axioms two
#print axioms variation_rise
#print axioms height
#print axioms height_pair

end GNRS.Draw
