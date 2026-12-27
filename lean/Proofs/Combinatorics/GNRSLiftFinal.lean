import Proofs.Combinatorics.GNRSLiftDescent
import Proofs.Combinatorics.GNRSFinishTheorem

/-!
# The descent at the constants of the structure theorem

`DescentAt` is `Descent` with the bounds determined by the excluded
order t. It holds for every sufficiently large number s of spare rows,
with a width n₀ depending only on t. Thus `Stepping` is the only
statement left in `gnrs_of_large`. It remains a hypothesis here.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open Bend

universe u v

theorem descentAt_large (t : ℕ) :
    ∃ s₀, ∀ s, s₀ ≤ s → ∃ n₀, DescentAt.{u} t s n₀ := by
  obtain ⟨s₀,n₀,h⟩ := descent_exists.{u} (κ := 2*(t+t)) (ℓ := chords t)
    (gmax := 2*((t+t)*(t+t))+1) (umax := PairGrid.needed (t+t)) (kmax := jumps t)
    (L := separation (jumps t)) (by rw [separation_last]; omega)
    (fun _ hk => (separation_step hk).ge) fun _ hk => separation_le hk
  exact ⟨s₀,fun s hs => ⟨n₀,h s hs n₀ le_rfl _⟩⟩

/-- The GNRS conjecture from the surgery step alone. -/
theorem gnrs_of_stepping (step : ∀ t, 1 ≤ t → ∀ s, SteppingAt.{u} t s) :
    Problem.Conjecture.{u,v} :=
  gnrs_of_large step fun t _ => descentAt_large t

#print axioms descentAt_large
#print axioms gnrs_of_stepping
end GNRS.Tiles
