import Proofs.Combinatorics.GNRSLiftFinal
import Proofs.Combinatorics.GNRSSurgeryShapeCompose

/-!
# The constants of the surgery step

A split must keep at least as many parallel chords as the thickness of
a recorded handle, since a later handle uses the chords of the first
strip. The separations double at every step, so this holds by a wide
margin for the constants in `SteppingAt`.

`gnrs_of_stages` states what is left of the proof. The six stages are
hypotheses in this file. They are not proved here.
-/

noncomputable section
namespace GNRS.Tiles
open Bend

universe u v

/-- Every step before the last at least doubles the separation. -/
theorem spread_large (J : ℕ) : ∀ i ≤ J, 8*2^i ≤ spread J i := by
  intro i
  induction i with
  | zero => intro _; simp [spread]
  | succ i ih =>
    intro h
    have := ih (by omega)
    rw [spread,pow_succ]
    calc 8*(2^i*2) = 2*(8*2^i) := by ring
      _ ≤ (2*(J-i)) * spread J i := Nat.mul_le_mul (by omega) this

/-- The jump bound exceeds the order of the excluded clique. -/
theorem order_le_jumps (t : ℕ) : t ≤ jumps t := by
  have a : t+t ≤ PairGrid.needed (t+t) := by
    unfold PairGrid.needed CrossGrid.span
    nlinarith
  have b : PairGrid.needed (t+t) ≤
      Chord.intervalBound (PairGrid.needed (t+t)) (Chord.remoteBound (PairGrid.needed (t+t))) :=
    Nat.le_mul_of_pos_right _ (Chord.remoteBound_pos _)
  have c (N : ℕ) : N ≤ Chord.choiceBound N := by
    unfold Chord.choiceBound
    nlinarith
  have d := c (Chord.intervalBound (PairGrid.needed (t+t))
    (Chord.remoteBound (PairGrid.needed (t+t))))
  change t ≤ Chord.choiceBound _
  omega

/-- The parallel chords kept at a split suffice for a thick handle. -/
theorem thickness_le_chords (t : ℕ) : 2*(t+t) ≤ chords t := by
  have a := spread_large (jumps t) (jumps t) le_rfl
  have b : jumps t < 2^(jumps t) := Nat.lt_two_pow_self
  have c : chords t = spread (jumps t) (jumps t) := by
    rw [chords,separation,Nat.sub_zero]
  have := order_le_jumps t
  omega

/-- The GNRS conjecture from the six stages of the surgery. `Joining`
is only needed when κ is at most ℓ. -/
theorem gnrs_of_stages (extract : ∀ t s, Extracting.{u} t s)
    (cap : ∀ t κ s, Capping.{u} t κ s) (opening : ∀ t s, Opening.{u} t s)
    (join : ∀ t κ ℓ s, κ ≤ ℓ → Joining.{u} t κ ℓ s) (part : ∀ t ℓ s, Parting.{u} t ℓ s)
    (close : ∀ t ℓ k s, Closing.{u} t ℓ k s) : Problem.Conjecture.{u,v} :=
  gnrs_of_stepping fun t _ s => stepping_of_parts (extract t s) (cap t _ s) (opening t s)
    (join t _ _ s (thickness_le_chords t)) (part t _ s) (close t _ _ s)

#print axioms spread_large
#print axioms order_le_jumps
#print axioms thickness_le_chords
#print axioms gnrs_of_stages
end GNRS.Tiles
