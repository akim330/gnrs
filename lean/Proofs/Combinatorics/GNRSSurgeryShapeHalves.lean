module

public import Proofs.Combinatorics.GNRSSurgeryShapeTwin

/-!
# The two societies after deleting a separator

If the two rings of a `Twin` are not joined by many paths, a bounded
separator X is deleted. The common society then falls into two
disjoint cells. The bare rims and the surface are unchanged. Each
channel is trimmed to start at the row where the separator was found,
because X may meet earlier rows.

Unless nothing at all has been deleted, some deleted vertex z has an
edge into both cells, to a vertex joined to the near rim of that cell.
This is the input for the fans of KTW Step 15.

This file contains definitions only.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend Strip

universe u
variable {V : Type u} [Fintype V]
variable {E : SimpleGraph V} {T Z S : Set V} {q m n d : ℕ} {f : Fin q → List V} {i : Fin q}
  {a : Active E T Z (f i) n d} {A : Surface S (Set.range f) m}
  {D : Column.Rotation a.P} {c e : ℕ}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim}
  {W K : Set V} {ℓ n₁ d₁ : ℕ}

/-- The separated state. The graph of both cells is still the graph E₂
of the twin state, and X is the separator. -/
structure Halves (tw : Twin a A h g W K ℓ n₁ d₁) (X : Set V) (n₂ d₂ : ℕ) where
  paid : X ⊆ tw.T₂
  /-- The separator avoids the bare rims, which lie on the surface. -/
  off : ∀ j, Disjoint X (nodes (tw.r j))
  C : Fin 2 → Set V
  sub : ∀ j, C j ⊆ tw.T₂ \ X
  apart : Disjoint (C 0) (C 1)
  cover : tw.T₂ ⊆ C 0 ∪ C 1 ∪ (Z ∪ W ∪ X)
  cut : ∀ x ∈ C 0, ∀ y ∈ C 1, ¬ tw.E₂.Adj x y
  cols : Fin 2 → ℕ
  deep : Fin 2 → ℕ
  act : ∀ j, Active tw.E₂ (C j) (Z ∪ W ∪ X) (tw.r j) (cols j) (deep j)
  many : ∀ j, n₂ ≤ cols j
  depth : ∀ j, d₂ ≤ deep j
  /-- The channels are parts of the channels of the twin state. -/
  pick : ∀ j, Fin (cols j) → Fin (tw.cols j)
  inc : ∀ j, StrictMono (pick j)
  base : Fin 2 → ℕ
  later : ∀ j, tw.base j ≤ base j
  /-- The rows still in use are rows of the channels of the twin state. -/
  inner : ∀ j, base j + deep j ≤ tw.base j + tw.deep j
  place : ∀ j, Inside a (act j) (tw.col j ∘ pick j) (base j) e (pressed E T W K) K g
  /-- The remaining wheels contain the parent's blocks as before. -/
  blocks : ∀ j, ∀ i < deep j, ∀ x,
    nodes ((a.U.wheel (base j+i)).block (tw.col j (pick j x))) ⊆ nodes ((act j).U.wheel i).rim
  /-- The separator misses the columns still in use. -/
  clear : ∀ j x, Disjoint X (a.U.privatePath (base j+1) e (tw.col j (pick j x)))
  /-- If nothing was deleted, both sides are entire sides of the strip.
  Otherwise a deleted vertex z is attached to both sides. -/
  entry : W ∪ X = ∅ ∨ ∃ z ∈ W ∪ X, ∀ j, ∃ y ∈ C j,
    (internal E T ⊔ pressed E T W K).Adj z y ∧
    ∃ u ∈ nodes (act j).L, ∃ Q ⊆ C j, (tw.E₂.induce Q).Connected ∧ y ∈ Q ∧ u ∈ Q ∧
      Q ∩ (act j).K ⊆ nodes (act j).L

end GNRS.Tiles
