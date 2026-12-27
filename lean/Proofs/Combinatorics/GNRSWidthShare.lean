import Proofs.Combinatorics.GNRSWidthPool

/-!
# Splitting an incoming station trace back into slots

Given an extended law with the correct pooled station trace, use
the slot proportions of each station pattern to split every row
lying above it. No division by a positive constant is assumed for
an absent pattern. Its total and every requested share vanish.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset

variable {V : Type*} {I : Type} {X Y : Set V} {s : Finset I}
  {A B C : I → Law V} {L M N : Law V} {x y : V} {i : I}

/-- Share of an extended row belonging to one prescribed slot.
This is the finite version of the interval splitting in §9.5. -/
def share (X : Set V) (N L : Law V) : Law V where
  Ω := N.Ω
  finite := N.finite
  bit := N.bit
  w j := N.w j * (L.patternMass X (N.bit j) / N.patternMass X (N.bit j))
  pos j := mul_nonneg (N.pos j)
    (div_nonneg (L.patternMass_nonneg _ _) (N.patternMass_nonneg _ _))

theorem share_pattern (X : Set V) (N L : Law V) (b : V → Bool) :
    (share X N L).patternMass X b =
      N.patternMass X b * (L.patternMass X b / N.patternMass X b) := by
  change (∑ j, if Set.EqOn (N.bit j) b X then
    N.w j * (L.patternMass X (N.bit j) / N.patternMass X (N.bit j)) else 0) = _
  rw [show N.patternMass X b * (L.patternMass X b / N.patternMass X b) =
      ∑ j, (if Set.EqOn (N.bit j) b X then N.w j else 0) *
        (L.patternMass X b / N.patternMass X b) from sum_mul _ _ _]
  apply sum_congr rfl
  intro j _
  by_cases e : Set.EqOn (N.bit j) b X
  · rw [ite_eq_left e, ite_eq_left e, N.patternMass_congr e, L.patternMass_congr e]
  · rw [ite_eq_right e, ite_eq_right e, zero_mul]

theorem share_exact (agree : N.AgreeOn (pool s A) X) (hi : i ∈ s) (b : V → Bool) :
    (share X N (A i)).patternMass X b = (A i).patternMass X b := by
  rw [share_pattern]
  rcases (N.patternMass_nonneg X b).eq_or_lt with e | pos
  · have le : (A i).patternMass X b ≤ N.patternMass X b := by
      rw [agree.patternMass, pool_pattern]
      exact single_le_sum (fun j _ => (A j).patternMass_nonneg X b) hi
    rw [← e, zero_mul]
    exact ((A i).patternMass_nonneg _ _).antisymm (le.trans_eq e.symm)
  · exact mul_div_cancel₀ _ pos.ne'

/-- Each selected slot agrees exactly with its prescribed trace. -/
theorem share_agree [Fintype V] (agree : N.AgreeOn (pool s A) X) (hi : i ∈ s) :
    (share X N (A i)).AgreeOn (A i) X := by
  intro F hf
  rw [Law.integral_patterns _ hf, Law.integral_patterns (A i) hf]
  exact sum_congr rfl fun _ _ => by rw [share_exact agree hi]

/-- Row-by-row recovery before pushing forward to bit assignments. -/
theorem share_sum (agree : N.AgreeOn (pool s A) X) (j : N.Ω) :
    (∑ i ∈ s, (share X N (A i)).w j) = N.w j := by
  change (∑ i ∈ s, N.w j * ((A i).patternMass X (N.bit j) /
    N.patternMass X (N.bit j))) = N.w j
  rcases (N.pos j).eq_or_lt with e | pos
  · simp [← e]
  have hn := (pos.trans_le (N.le_patternMass X j)).ne'
  rw [← mul_sum, ← sum_div, ← pool_pattern, ← agree.patternMass, div_self hn, mul_one]

/-- The pooled split law is the entire extension on all vertices. -/
theorem share_pool (agree : N.AgreeOn (pool s A) X) :
    (pool s (fun i => share X N (A i))).AgreeOn N Set.univ := by
  intro F _
  rw [pool_integral]
  change (∑ i ∈ s, ∑ j : N.Ω, (share X N (A i)).w j * F (N.bit j)) =
    ∑ j : N.Ω, N.w j * F (N.bit j)
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_mul, share_sum agree]

#print axioms share_pattern
#print axioms share_exact
#print axioms share_agree
#print axioms share_sum
#print axioms share_pool

end GNRS.Width
