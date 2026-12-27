import Proofs.Combinatorics.GNRSBendGrasp
import Proofs.Combinatorics.GNRSBendHandle

/-!
# Successive thick handles and crosscaps on an annulus

We use the cyclic matching conventions of GNRS.Bend. A different
local cut can be used to witness each pattern, while one global
cut lists the patterns in sequence. They can be of mixed types.

For a clique of order p we run p disjoint branches along successive
rows of the annulus. A crosscap can reverse the first k rows.
A handle can rotate these k rows in either direction. In both cases
we can send the last of them to row zero or send the first to the
last, while the rows beyond the prefix are unchanged. Two such
moves bring any prescribed pair of branches into adjacent rows.
-/

noncomputable section
open scoped Classical
namespace GNRS.Bend
open SimpleGraph Grid.Route

universe u
variable {V : Type u} {G : SimpleGraph V} {n p k l t q r s i j a b : ℕ}
  {M N : Family n} {o u v x y c d e z : Fin n} {σ τ : ℕ → ℕ}

/-- Each selected family lies in a separate increasing interval.
The orders of its own two or four blocks can start at any cut.
No condition on the unused chords of M is needed. -/
structure Successive (M : Family n) (o : Fin n) (t k : ℕ) where
  part : Fin t → Family n
  sub : ∀ i, part i ⊆ M
  thick : ∀ i, Crosscap (part i) k ∨ Handle (part i) k
  before : ∀ i j, i < j → ∀ x y, Marked (part i) x → Marked (part j) y →
    clock o x < clock o y

namespace Surface

/-- All the relevant endpoints are strictly after c and at or
before d, in clockwise order starting at o. -/
def Within (N : Family n) (o c d : Fin n) : Prop :=
  ∀ z, Marked N z → clock o c < clock o z ∧ clock o z ≤ clock o d

/-- A prefix permutation implemented by chords in one interval.
The first endpoints increase with the entering row. Exits decrease
with the departing row, so no later upward path crosses a branch
already on its way out. No column need be reserved after d. -/
structure Jump (M : Family n) (o c d : Fin n) (k : ℕ) (σ : ℕ → ℕ) where
  x : ℕ → Fin n
  y : ℕ → Fin n
  room : clock o c < clock o d
  first : ∀ i < k, clock o c < clock o (x i)
  last : ∀ i < k, clock o (y i) ≤ clock o d
  apart : ∀ i < k, ∀ j < k, clock o (x i) < clock o (y j)
  chord : ∀ i < k, ({x i,y i} : Chord n) ∈ M
  enter : ∀ i < k, ∀ j < k, i < j → clock o (x i) < clock o (x j)
  leave : ∀ i < k, ∀ j < k, σ i < σ j → clock o (y j) < clock o (y i)
  low : ∀ i < k, σ i < k
  idle : ∀ i, k ≤ i → σ i = i
  inj : Function.Injective σ

/-- The two operations we require at a given pattern. They need
only realize a single prescribed displacement of a prefix endpoint. -/
structure Moves (M : Family n) (o c d : Fin n) (p : ℕ) : Prop where
  front : ∀ k, 1 ≤ k → k ≤ p → ∃ σ, Nonempty (Jump M o c d k σ) ∧ σ (k-1) = 0
  back : ∀ k, 1 ≤ k → k ≤ p → ∃ σ, Nonempty (Jump M o c d k σ) ∧ σ 0 = k-1

#print axioms Successive
#print axioms Within
#print axioms Jump
#print axioms Moves

end Surface
end GNRS.Bend
