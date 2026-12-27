module

public import Proofs.Combinatorics.GNRSSurgeryState
public import Proofs.Combinatorics.GNRSGridInterfaces

/-!
# The target of the surgery files

`Stepping` says that a large crooked transaction in one active cell
allows one surgery. Either the cell is replaced by a single active cell
and a thick handle or crosscap is recorded beside it, or it is replaced
by two active cells with many parallel chords between them. In the
second case there is a cross on both sides, unless a deleted vertex can
be reached from both sides by large linkages.

This file contains definitions only. `Stepping` is a statement, not a
theorem.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend Function

universe u

section Local
variable {V : Type u} [Fintype V] {G E E' E₁ E₂ : SimpleGraph V} {M M' M₁ M₂ : List V}
  {T T' T₁ T₂ Z Z' Z₁ Z₂ : Set V} {n d n' d' n₁ d₁ n₂ d₂ : ℕ}
  {F : SimpleGraph V} {K W₀ : Set V}

/-- A child whose columns all precede the marks of a thick pattern N,
read from the cut v. The pattern is realized on the parent's gates, in
the old graph, and misses the child. -/
structure Recorded (a : Active E T Z M n d) (p : Press (internal E T) F T K W₀)
    (a' : Active E' T' Z' M' n' d') (f : Fin n' → Fin n) (s e : ℕ) {D : Column.Rotation a.P}
    (l : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim) (κ : ℕ) : Prop where
  child : Inside a a' f s e F K l
  pattern : ∃ (N : Family n) (B : Chord n → Set V) (v : Fin n), Matching N ∧
    (Crosscap N κ ∨ Handle N κ) ∧ StrictMono (clock v ∘ f) ∧
    (∀ i x, Marked N x → clock v (f i) < clock v x) ∧
    Ear.Routes (internal E T) (a.region l) (a.U.stop (e-1)) N B ∧ Aside a p T' f s e N B

/-- m parallel chords x j, y j separate the columns of the two children.
In the order from v come the first child, all x, the second child, and
all y in reverse. -/
structure Parted (a : Active E T Z M n d) (p : Press (internal E T) F T K W₀)
    (a₁ : Active E₁ T₁ Z₁ M₁ n₁ d₁) (a₂ : Active E₂ T₂ Z₂ M₂ n₂ d₂)
    (f₁ : Fin n₁ → Fin n) (f₂ : Fin n₂ → Fin n) (s₁ s₂ e : ℕ) {D : Column.Rotation a.P}
    (l : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim) {m : ℕ}
    (v : Fin n) (x y : Fin m → Fin n) (B : Chord n → Set V) : Prop where
  first : Inside a a₁ f₁ s₁ e F K l
  second : Inside a a₂ f₂ s₂ e F K l
  apart : Disjoint T₁ T₂
  -- The columns of one child miss the other child. They are kept, so
  -- they also miss its lifts.
  tail₁ : ∀ j, Disjoint (a.U.privatePath (s₁+1) e (f₁ j)) T₂
  tail₂ : ∀ j, Disjoint (a.U.privatePath (s₂+1) e (f₂ j)) T₁
  mono₁ : StrictMono (clock v ∘ f₁)
  mono₂ : StrictMono (clock v ∘ f₂)
  inc : StrictMono (clock v ∘ x)
  dec : StrictAnti (clock v ∘ y)
  lead : ∀ i j, clock v (f₁ i) < clock v (x j)
  mid : ∀ i j, clock v (x j) < clock v (f₂ i)
  back : ∀ i j, clock v (f₂ i) < clock v (y j)
  routes : Ear.Routes (internal E T) (a.region l) (a.U.stop (e-1))
    (Finset.univ.image fun j => ({x j,y j} : Chord n)) B
  aside₁ : Aside a p T₁ f₁ s₁ e (Finset.univ.image fun j => ({x j,y j} : Chord n)) B
  aside₂ : Aside a p T₂ f₂ s₂ e (Finset.univ.image fun j => ({x j,y j} : Chord n)) B

/-- The region Q on one side in which old routes and the paths leading
to the deleted vertex are rerouted. It contains the child's columns out
to the parent's gates, and the lift of every route of the child that
starts in it stays in it. The exits W are linked to those gates inside
Q. All of this is in the old graph. An exit may be a dropped vertex. -/
structure Flank (a : Active E T Z M n d) (p : Press (internal E T) F T K W₀)
    (_a' : Active E' T' Z' M' n' d')
    (f : Fin n' → Fin n) (s e : ℕ) {D : Column.Rotation a.P}
    (l : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim)
    (Q W : Set V) (m : ℕ) : Prop where
  sub : Q ⊆ a.region l
  columns : ∀ j, a.U.privatePath (s+1) e (f j) ⊆ Q
  closed : ∀ A ⊆ T', ((internal E' T').induce A).Connected → (A ∩ Q).Nonempty → p.lift A ⊆ Q
  gates : ∀ j, a.U.stop (e-1) j ∈ Q → j ∈ Set.range f
  exits : W ⊆ Q
  link : Grid.Linkage ((internal E T).induce Q)
    (Subtype.val ⁻¹' Set.range (a.U.stop (e-1) ∘ f)) (Subtype.val ⁻¹' W) m

/-- Linkages of order m from the two children's gates to exits, any two
of which on opposite sides are joined through the deleted region. -/
def Crossover (a : Active E T Z M n d) (p : Press (internal E T) F T K W₀)
    (a₁ : Active E₁ T₁ Z₁ M₁ n₁ d₁) (a₂ : Active E₂ T₂ Z₂ M₂ n₂ d₂)
    (f₁ : Fin n₁ → Fin n) (f₂ : Fin n₂ → Fin n) (s₁ s₂ e : ℕ) {D : Column.Rotation a.P}
    (l : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim)
    (N : Family n) (B : Chord n → Set V) (m : ℕ) : Prop :=
  ∃ Q₁ W₁ Q₂ W₂ : Set V, Flank a p a₁ f₁ s₁ e l Q₁ W₁ m ∧ Flank a p a₂ f₂ s₂ e l Q₂ W₂ m ∧
    Disjoint Q₁ Q₂ ∧ (∀ q ∈ N, Disjoint (B q) (Q₁ ∪ Q₂)) ∧
    ∀ w₁ ∈ W₁, ∀ w₂ ∈ W₂, ∃ C ⊆ a.region l, ((internal E T).induce C).Connected ∧
      w₁ ∈ C ∧ w₂ ∈ C ∧ C ∩ Q₁ ⊆ {w₁} ∧ C ∩ Q₂ ⊆ {w₂} ∧
      Disjoint C (Set.range (a.U.stop (e-1))) ∧ ∀ q ∈ N, Disjoint C (B q)

end Local

section Global
open Depth.Surface.System
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {S Z : Set V} {q m : ℕ}

/-- The system after replacing cell i by b new cells. At most w vertices
W of the old cell are deleted. The pieces of the old cell off K ∪ W are
dropped and their attachments completed, so the surrounding graph G is
replaced by H. The graph F is the resulting graph of the old cell, and
`press` returns its connected sets. At the end of the process `back`
returns a central piece of H to G. Every new cell has a channel with at
least n' columns and depth at least d'. Other cells are literally
unchanged. -/
structure Successor (t : ℕ) (G : SimpleGraph V) (S Z : Set V) (f : Fin q → List V)
    (cell : Fin q → Set V) (net : Fin q → SimpleGraph V) (i : Fin q)
    (b m' w n' d' : ℕ) where
  H : SimpleGraph V
  S' : Set V
  W : Set V
  K : Set V
  F : SimpleGraph V
  press : Press (internal (net i) (cell i)) F (cell i) K W
  r : Fin b → List V
  block : Fin b → Set V
  fresh : Fin b → SimpleGraph V
  surf : Surface S' (Set.range (revise {i} f r)) m'
  cols : Fin b → ℕ
  deep : Fin b → ℕ
  act : ∀ j, Active (fresh j) (block j) (Z ∪ W) (r j) (cols j) (deep j)
  old : S ⊆ S'
  small : W.ncard ≤ w
  wide : ∀ j, n' ≤ cols j
  depth : ∀ j, d' ≤ deep j
  clean : Disjoint S' (Z ∪ W)
  sys : Surface.System H (Z ∪ W) surf (revise {i} cell block) (revise {i} net fresh)
  faith : Faithful H (Z ∪ W) (revise {i} cell block) (revise {i} net fresh)
  supp : Supported H (unionCells S' (revise {i} cell block) ∪ (Z ∪ W))
  no : NoBiclique H (Z ∪ W) t
  back : Returns G S H S' (Z ∪ W)

/-- One surgery at each cell with a sufficiently large crooked
transaction. Here t is the excluded biclique order, κ the thickness of
recorded surface patterns, ℓ the number of parallel chords, h the order
of the linkages to a deleted vertex, and s the number of spare rows in
`Active.Free`. The new channels can be prescribed as large as needed.
The surface parameter m counts Euler genus plus the number of holes, so
a crosscap adds one, a handle adds two, and a split adds one hole. -/
def Stepping (t κ ℓ h s : ℕ) : Prop :=
  ∀ n' d' : ℕ, ∃ N₀ D₀ K₀ w : ℕ, 4 ≤ K₀ ∧
    ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {S Z : Set V} {q m : ℕ}
      {f : Fin q → List V} {cell : Fin q → Set V} {net : Fin q → SimpleGraph V}
      {A : Surface S (Set.range f) m} {i : Fin q} {n d : ℕ}
      (a : Active (net i) (cell i) Z (f i) n d),
      Surface.System G Z A cell net → Faithful G Z cell net → NoBiclique G Z t →
      Supported G (unionCells S cell ∪ Z) → Disjoint S Z →
      N₀ ≤ n → D₀ ≤ d → a.Turbulent K₀ →
      (∃ m', (m' = m+1 ∨ m' = m+2) ∧ ∃ (R : Successor t G S Z f cell net i 1 m' w n' d')
          (g : Fin (R.cols 0) → Fin n) (r e : ℕ) (D : Column.Rotation a.P)
          (l : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel e).rim),
          e + s ≤ d ∧ a.Cuts D ∧ Oriented a.U e l ∧
          Recorded a R.press (R.act 0) g r e l κ) ∨
      (∃ (R : Successor t G S Z f cell net i 2 (m+1) w n' d')
          (g₁ : Fin (R.cols 0) → Fin n) (g₂ : Fin (R.cols 1) → Fin n) (r₁ r₂ e : ℕ)
          (D : Column.Rotation a.P)
          (l : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel e).rim)
          (v : Fin n) (x y : Fin ℓ → Fin n) (B : Chord n → Set V),
          e + s ≤ d ∧ a.Cuts D ∧ Oriented a.U e l ∧
          Parted a R.press (R.act 0) (R.act 1) g₁ g₂ r₁ r₂ e l v x y B ∧
          ((¬ (R.act 0).Free s (Nested · 1) ∧ ¬ (R.act 1).Free s (Nested · 1)) ∨
            Crossover a R.press (R.act 0) (R.act 1) g₁ g₂ r₁ r₂ e l
              (Finset.univ.image fun j => ({x j,y j} : Chord n)) B h))

end Global
end GNRS.Tiles
