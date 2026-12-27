module

public import Proofs.Combinatorics.GNRSSurgeryTarget

/-!
# The bounds that fall after a surgery

`Bounded` collects the three upper bounds carried by one active cell.
`Descent` states how they fall in each outcome of `Stepping`. Both
children of a split with a deleted vertex lose a jump, so the induction
never has to know which of them contains a cross.

This file contains definitions only. `Descent` is a statement, not a
theorem.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend

universe u

/-- No g successive thick patterns, no u nested crosses and no leap with
k jumps at separation L k, at any row with s spare rows outside. -/
structure Active.Bounded {V : Type u} [Fintype V] {E : SimpleGraph V} {T Z : Set V}
    {M : List V} {n d : ℕ} (a : Active E T Z M n d) (κ s : ℕ) (L : ℕ → ℕ)
    (g u k : ℕ) : Prop where
  thick : a.Free s (Thick κ g)
  nested : a.Free s (Nested · u)
  leap : a.Free s (Leaping (L k) k)

/-- The three local reasons for a decrease. The children must have at
least n₀ columns, which leaves room to rotate a pattern in them. The
size of a pattern, and hence the s rows needed to rotate it, depends on
the upper bounds gmax, umax and kmax for the three parameters. This is
to be proved for all large s and n₀ provided that 1 ≤ L kmax,
2*(k+1)*L (k+1) ≤ L k for k < kmax, and L k ≤ ℓ for k ≤ kmax. -/
structure Descent (κ ℓ h s n₀ gmax umax kmax : ℕ) (L : ℕ → ℕ) : Prop where
  /-- The recorded pattern extends g patterns of the child. -/
  one : ∀ {V : Type u} [Fintype V] {E E' F : SimpleGraph V} {M M' : List V}
    {T T' Z Z' K W : Set V} {n d n' d' : ℕ} (a : Active E T Z M n d)
    (p : Press (internal E T) F T K W) (a' : Active E' T' Z' M' n' d')
    (f : Fin n' → Fin n) (r e g : ℕ)
    (D : Column.Rotation a.P)
    (l : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim),
    g ≤ gmax → n₀ ≤ n' → e + s ≤ d → a.Cuts D → Oriented a.U e l →
    Recorded a p a' f r e l κ → a.Free s (Thick κ (g+1)) → a'.Free s (Thick κ g)
  /-- A cross on either side surrounds the nested crosses on the other. -/
  nested : ∀ {V : Type u} [Fintype V] {E E₁ E₂ F : SimpleGraph V} {M M₁ M₂ : List V}
    {T T₁ T₂ Z Z₁ Z₂ K W : Set V} {n d n₁ d₁ n₂ d₂ : ℕ} (a : Active E T Z M n d)
    (p : Press (internal E T) F T K W) (a₁ : Active E₁ T₁ Z₁ M₁ n₁ d₁)
    (a₂ : Active E₂ T₂ Z₂ M₂ n₂ d₂)
    (f₁ : Fin n₁ → Fin n) (f₂ : Fin n₂ → Fin n) (r₁ r₂ e u : ℕ) (D : Column.Rotation a.P)
    (l : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim)
    (v : Fin n) (x y : Fin ℓ → Fin n) (B : Chord n → Set V),
    u ≤ umax → n₀ ≤ n₁ → n₀ ≤ n₂ → e + s ≤ d → a.Cuts D → Oriented a.U e l →
    Parted a p a₁ a₂ f₁ f₂ r₁ r₂ e l v x y B →
    ¬ a₁.Free s (Nested · 1) → ¬ a₂.Free s (Nested · 1) → a.Free s (Nested · (u+1)) →
    a₁.Free s (Nested · u) ∧ a₂.Free s (Nested · u)
  /-- A path through the deleted region adds a jump on either side. -/
  leap : ∀ {V : Type u} [Fintype V] {E E₁ E₂ F : SimpleGraph V} {M M₁ M₂ : List V}
    {T T₁ T₂ Z Z₁ Z₂ K W : Set V} {n d n₁ d₁ n₂ d₂ : ℕ} (a : Active E T Z M n d)
    (p : Press (internal E T) F T K W) (a₁ : Active E₁ T₁ Z₁ M₁ n₁ d₁)
    (a₂ : Active E₂ T₂ Z₂ M₂ n₂ d₂)
    (f₁ : Fin n₁ → Fin n) (f₂ : Fin n₂ → Fin n) (r₁ r₂ e k : ℕ) (D : Column.Rotation a.P)
    (l : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim)
    (v : Fin n) (x y : Fin ℓ → Fin n) (B : Chord n → Set V),
    k+1 ≤ kmax → n₀ ≤ n₁ → n₀ ≤ n₂ → 2*(k+1) ≤ h+1 → e + s ≤ d →
    a.Cuts D → Oriented a.U e l → Parted a p a₁ a₂ f₁ f₂ r₁ r₂ e l v x y B →
    Crossover a p a₁ a₂ f₁ f₂ r₁ r₂ e l
      (Finset.univ.image fun j => ({x j,y j} : Chord n)) B h →
    a.Free s (Leaping (L (k+1)) (k+1)) →
    a₁.Free s (Leaping (L k) k) ∧ a₂.Free s (Leaping (L k) k)

end GNRS.Tiles
