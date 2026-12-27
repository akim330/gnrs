import Proofs.Combinatorics.GNRSLiftJump
import Proofs.Combinatorics.GNRSLiftSwap
import Proofs.Combinatorics.GNRSSurgeryDescent

/-!
# The bounds fall after every surgery

This proves `Descent` for explicit parameters. With upper bounds gmax,
umax and kmax for the three parameters, all patterns to be rotated have
at most `descentSize` marked sites. The number s of spare rows must
exceed the depth used to rotate that many sites, and the children need
twice as many columns.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open Bend Rotate

universe u

/-- A bound on the number of sites marked by any pattern in use. -/
def descentSize (κ ℓ gmax umax kmax : ℕ) : ℕ :=
  4*κ*gmax + 4*umax + (4*kmax*ℓ + 2*kmax)

variable {κ ℓ h s n₀ gmax umax kmax : ℕ} {L : ℕ → ℕ}

/-- The separations stay positive. -/
theorem separation_pos (last : 1 ≤ L kmax) (step : ∀ k < kmax, 2*(k+1)*L (k+1) ≤ L k)
    {k : ℕ} (hk : k ≤ kmax) : 1 ≤ L k := by
  induction hk using Nat.decreasingInduction with
  | self => exact last
  | of_succ k lt ih =>
    refine le_trans ?_ (step k lt)
    exact Nat.mul_pos (by omega) ih

/-- All three local reasons for a decrease. -/
theorem descent (last : 1 ≤ L kmax) (step : ∀ k < kmax, 2*(k+1)*L (k+1) ≤ L k)
    (cap : ∀ k ≤ kmax, L k ≤ ℓ) (deep : rotateDepth (descentSize κ ℓ gmax umax kmax) < s)
    (wide : 2*descentSize κ ℓ gmax umax kmax < n₀) :
    Descent.{u} κ ℓ h s n₀ gmax umax kmax L := by
  have hℓ : 0 < ℓ := last.trans (cap kmax le_rfl)
  constructor
  · intro V _ E E' F M M' T T' Z Z' K W n d n' d' a p a' f r e g D l hg hn es c o rec no
    have few : 4*κ*g ≤ descentSize κ ℓ gmax umax kmax := by
      have := Nat.mul_le_mul_left (4*κ) hg
      unfold descentSize
      omega
    exact rec.descend (by omega) few (by omega) deep es c o no
  · intro V _ E E₁ E₂ F M M₁ M₂ T T₁ T₂ Z Z₁ Z₂ K W n d n₁ d₁ n₂ d₂ a p a₁ a₂ f₁ f₂ r₁ r₂
      e u D l v x y B hu h₁ h₂ es c o q x₁ x₂ no
    have few : 4*u ≤ descentSize κ ℓ gmax umax kmax := by
      unfold descentSize
      omega
    have q' := q.swap hℓ (by omega)
    exact ⟨q'.nested_second hℓ (by omega) (by omega) few (by omega) deep es c o x₂ no,
      q.nested_second hℓ (by omega) (by omega) few (by omega) deep es c o x₁ no⟩
  intro V _ E E₁ E₂ F M M₁ M₂ T T₁ T₂ Z Z₁ Z₂ K W n d n₁ d₁ n₂ d₂ a p a₁ a₂ f₁ f₂ r₁ r₂
    e k D l v x y B hk h₁ h₂ big es c o q cr no
  have few : 4*k*L k+2*k ≤ descentSize κ ℓ gmax umax kmax := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 4 (show k ≤ kmax by omega)) (cap k (by omega))
    unfold descentSize
    omega
  have one := separation_pos last step hk
  have le := cap (k+1) hk
  have st := step k (by omega)
  have q' := q.swap hℓ (by omega)
  have cr' : Crossover a p a₁ a₂ f₁ f₂ r₁ r₂ e l (rungs x y) B h := cr
  exact ⟨q'.leap_second cr'.swap one le st big (by omega) few (by omega) deep es c o no,
    q.leap_second cr' one le st big (by omega) few (by omega) deep es c o no⟩

/-- The thresholds depend only on the numerical parameters. The order h
of the linkages is arbitrary, since `Descent` itself asks for enough. -/
theorem descent_exists (last : 1 ≤ L kmax) (step : ∀ k < kmax, 2*(k+1)*L (k+1) ≤ L k)
    (cap : ∀ k ≤ kmax, L k ≤ ℓ) :
    ∃ s₀ N₀, ∀ s ≥ s₀, ∀ n₀ ≥ N₀, ∀ h, Descent.{u} κ ℓ h s n₀ gmax umax kmax L :=
  ⟨rotateDepth (descentSize κ ℓ gmax umax kmax) + 1,2*descentSize κ ℓ gmax umax kmax + 1,
    fun _ hs _ hn _ => descent last step cap hs hn⟩

#print axioms separation_pos
#print axioms descent
#print axioms descent_exists
end GNRS.Tiles
