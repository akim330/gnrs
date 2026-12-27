import Proofs.Combinatorics.GNRSDrawCells
import Proofs.Combinatorics.GNRSCellWeight

/-!
# Independent signs of capped distances

See §6.4 (`sub:selected`) in `Papers/gnrs-article.tex`.

In §11 of `Research/GNRSChangingLengths.md` the active pieces of one
partition are a disjoint family. Give each piece its own fair sign and
use the capped interior distance for its amplitude. A pair leaving a
piece retains at least the full interior weight at its first vertex in
expected absolute difference, even after adding an arbitrary offset.
-/

noncomputable section
namespace GNRS.Draw
open Cells Finset

variable {V ι : Type*}

/-- One fair sign for an entire prescribed function. -/
def signed (g : V → ℝ) : Draw V where
  Ω := Bool
  finite := inferInstance
  w _ := 1 / 2
  pos _ := by norm_num
  total := by rw [Fintype.sum_bool]; norm_num
  f b v := if b then g v else -g v

lemma signed_mean (g : V → ℝ) (v : V) : (signed g).mean v = 0 := by
  change (∑ b : Bool, (1 / 2 : ℝ) * (if b then g v else -g v)) = 0
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

lemma signed_gain (g : V → ℝ) (v z : V) : (signed g).Gain v z |g v - g z| := by
  intro t
  change _ ≤ ∑ b : Bool, (1 / 2 : ℝ) *
    |t + ((if b then g v else -g v) - (if b then g z else -g z))|
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h := abs_sub (t + (g v - g z)) (t + (-g v - -g z))
  rw [show t + (g v - g z) - (t + (-g v - -g z)) = 2 * (g v - g z) by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith only [h]

variable [MetricSpace V] [Fintype ι]

/-- The raw independent sign process on a disjoint family. Empty cells
and an empty family are harmless. -/
theorem signs (P : Family V ι) :
    ∃ Q : Draw V, (∀ v, Q.mean v = 0) ∧
      (∀ v z r, |Q.f r v - Q.f r z| ≤ 2 * dist v z) ∧
      (∀ v, (∀ j, v ∉ P.cell j) → ∀ r, Q.f r v = 0) ∧
      ∀ j, ∀ v ∈ P.cell j, ∀ z ∉ P.cell j, Q.Gain v z (P.weight v) := by
  classical
  let g : ι → V → ℝ := fun j v => if v ∈ P.cell j then P.weight v else 0
  obtain ⟨Q, hQ⟩ := independent_sum univ (fun j => signed (g j))
  have off : ∀ j, ∀ v ∉ P.cell j, ∀ r, (signed (g j)).f r v = 0 := by
    intro j v hv r
    change Bool at r
    cases r <;> simp [signed, g, hv]
  have inside := hQ.inside P.disj off
  have across : ∀ v z, (¬ ∃ j, v ∈ P.cell j ∧ z ∈ P.cell j) → ∀ r, |Q.f r v| ≤ dist v z := by
    intro v z hvz r
    by_cases h : ∃ j, v ∈ P.cell j
    · obtain ⟨j, hv⟩ := h
      obtain ⟨s, hs⟩ := inside j r
      rw [hs v hv]
      change Bool at s
      cases s <;> simpa [signed, g, hv, abs_of_nonneg (P.nonneg v)] using
        P.across hv (show z ∉ P.cell j from fun hz => hvz ⟨j, hv, hz⟩)
    · rw [hQ.outside off (not_exists.mp h) r, abs_zero]
      exact dist_nonneg
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · intro v
    rw [hQ.mean]
    exact sum_eq_zero fun _ _ => signed_mean _ _
  · intro v z r
    by_cases hvz : ∃ j, v ∈ P.cell j ∧ z ∈ P.cell j
    · obtain ⟨j, hv, hz⟩ := hvz
      obtain ⟨s, hs⟩ := inside j r
      rw [hs v hv, hs z hz]
      change Bool at s
      have h : |g j v - g j z| ≤ 2 * dist v z := by
        simp only [g, ite_eq_left hv, ite_eq_left hz]
        linarith only [P.lip v z, dist_nonneg (x := v) (y := z)]
      cases s
      · change |-g j v - -g j z| ≤ _
        rw [neg_sub_neg, abs_sub_comm]
        exact h
      · exact h
    · have h₁ := across v z hvz r
      have h₂ := across z v (fun ⟨j, hz, hv⟩ => hvz ⟨j, hv, hz⟩) r
      rw [dist_comm] at h₂
      exact (abs_sub _ _).trans (by linarith only [h₁, h₂])
  · intro v hv
    exact hQ.outside off hv
  · intro j v hv z hz
    apply hQ.gain j (mem_univ _)
    have h := signed_gain (g j) v z
    simpa only [g, ite_eq_left hv, ite_eq_right hz, sub_zero, abs_of_nonneg (P.nonneg v)] using h

#print axioms signed
#print axioms signed_mean
#print axioms signed_gain
#print axioms signs

end GNRS.Draw
