module

public import Proofs.Combinatorics.GNRSSurgeryShapeHalves

/-!
# The stages of a surgery

Each definition is the exact statement of one part of the surgery step.
The parts can be proved independently.

* `Extracting` finds the first strip and compresses the system.
* `Capping` finishes when the strip is a crosscap.
* `Opening` glues a planar strip and gives two rings on one society.
* `Joining` finishes when many paths join the two rings.
* `Parting` deletes a separator between the two rings.
* `Closing` finds the crosses or the exits on both sides.

The parameters of a stage are chosen before those of all earlier
stages, so the depth of the first channel is chosen last.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend Strip Function

universe u

section Ends
variable {V : Type u} [Fintype V] {q m n d : ℕ}

/-- The hypotheses on the system before the surgery. -/
structure Site (t : ℕ) (G : SimpleGraph V) (S Z : Set V) {f : Fin q → List V}
    (A : Surface S (Set.range f) m) (cell : Fin q → Set V)
    (net : Fin q → SimpleGraph V) : Prop where
  sys : Surface.System G Z A cell net
  faith : Faithful G Z cell net
  no : NoBiclique G Z t
  supp : Supported G (unionCells S cell ∪ Z)
  clean : Disjoint S Z

variable (t κ ℓ k s : ℕ) (G : SimpleGraph V) (S Z : Set V) (f : Fin q → List V)
  (cell : Fin q → Set V) (net : Fin q → SimpleGraph V) (i : Fin q) (m w n' d' : ℕ)
  (a : Active (net i) (cell i) Z (f i) n d)

/-- The first outcome of `Stepping`: a crosscap or a handle. -/
def One : Prop :=
  ∃ m', (m' = m+1 ∨ m' = m+2) ∧ ∃ (R : Successor t G S Z f cell net i 1 m' w n' d')
    (g : Fin (R.cols 0) → Fin n) (r e : ℕ) (D : Column.Rotation a.P)
    (l : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel e).rim),
    e + s ≤ d ∧ a.Cuts D ∧ Oriented a.U e l ∧ Recorded a R.press (R.act 0) g r e l κ

/-- The second outcome of `Stepping`: two cells. -/
def Two : Prop :=
  ∃ (R : Successor t G S Z f cell net i 2 (m+1) w n' d')
    (g₁ : Fin (R.cols 0) → Fin n) (g₂ : Fin (R.cols 1) → Fin n) (r₁ r₂ e : ℕ)
    (D : Column.Rotation a.P)
    (l : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel e).rim)
    (v : Fin n) (x y : Fin ℓ → Fin n) (B : Chord n → Set V),
    e + s ≤ d ∧ a.Cuts D ∧ Oriented a.U e l ∧
    Parted a R.press (R.act 0) (R.act 1) g₁ g₂ r₁ r₂ e l v x y B ∧
    ((¬ (R.act 0).Free s (Nested · 1) ∧ ¬ (R.act 1).Free s (Nested · 1)) ∨
      Crossover a R.press (R.act 0) (R.act 1) g₁ g₂ r₁ r₂ e l
        (Finset.univ.image fun j => ({x j,y j} : Chord n)) B k)

end Ends

/-- The rows and the compression chosen by the first stage. The strip
lies inside row c, and patterns are read at row e. -/
structure Setting {V : Type u} [Fintype V] {q m n d : ℕ} (t s c₀ e₀ : ℕ)
    (G : SimpleGraph V) (S Z : Set V) {f : Fin q → List V} (A : Surface S (Set.range f) m)
    (cell : Fin q → Set V) (net : Fin q → SimpleGraph V) (i : Fin q)
    (a : Active (net i) (cell i) Z (f i) n d) {D : Column.Rotation a.P} {c e : ℕ}
    (h : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel c).rim)
    (g : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel e).rim)
    (W K : Set V) (H : SimpleGraph V) : Prop where
  site : Site t G S Z A cell net
  low : c₀ ≤ c
  high : c + e₀ ≤ e
  spare : e + s ≤ d
  cuts : a.Cuts D
  first : Oriented a.U c h
  second : Oriented a.U e g
  base : Base t G S Z A cell net i W K H

/-- S1. The numbers of bars and of unused columns may depend on the
type of the strip. -/
def Extracting (t s : ℕ) : Prop :=
  ∀ (k room : Bool → ℕ) (c₀ e₀ : ℕ), ∃ N₀ D₀ K₀ w : ℕ, 4 ≤ K₀ ∧
    ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {S Z : Set V} {q m : ℕ}
      {f : Fin q → List V} {cell : Fin q → Set V} {net : Fin q → SimpleGraph V}
      {A : Surface S (Set.range f) m} {i : Fin q} {n d : ℕ}
      (a : Active (net i) (cell i) Z (f i) n d), Site t G S Z A cell net →
      N₀ ≤ n → D₀ ≤ d → a.Turbulent K₀ →
      ∃ (rev : Bool) (D : Column.Rotation a.P) (c e : ℕ)
        (h : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel c).rim)
        (g : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel e).rim)
        (W K : Set V) (H : SimpleGraph V), W.ncard ≤ w ∧
        Setting t s c₀ e₀ G S Z A cell net i a h g W K H ∧
        Nonempty (Extract a h W K rev (k rev) (room rev))

/-- S2 and S3 for a crosscap. Nothing more is deleted. -/
def Capping (t κ s : ℕ) : Prop :=
  ∀ n' d' : ℕ, ∃ k room c₀ e₀ : ℕ,
    ∀ {V : Type u} [Fintype V] {G H : SimpleGraph V} {S Z W K : Set V} {q m : ℕ}
      {f : Fin q → List V} {cell : Fin q → Set V} {net : Fin q → SimpleGraph V}
      {A : Surface S (Set.range f) m} {i : Fin q} {n d c e w : ℕ}
      {a : Active (net i) (cell i) Z (f i) n d} {D : Column.Rotation a.P}
      {h : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel c).rim}
      {g : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel e).rim},
      W.ncard ≤ w → Setting t s c₀ e₀ G S Z A cell net i a h g W K H →
      Extract a h W K false k room → One t κ s G S Z f cell net i m w n' d' a

/-- S2 and S4 for a planar strip. -/
def Opening (t s : ℕ) : Prop :=
  ∀ ℓ n₁ d₁ : ℕ, ∃ k room c₀ e₀ : ℕ,
    ∀ {V : Type u} [Fintype V] {G H : SimpleGraph V} {S Z W K : Set V} {q m : ℕ}
      {f : Fin q → List V} {cell : Fin q → Set V} {net : Fin q → SimpleGraph V}
      {A : Surface S (Set.range f) m} {i : Fin q} {n d c e : ℕ}
      {a : Active (net i) (cell i) Z (f i) n d} {D : Column.Rotation a.P}
      {h : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel c).rim}
      {g : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel e).rim},
      Setting t s c₀ e₀ G S Z A cell net i a h g W K H →
      Extract a h W K true k room → Nonempty (Twin a A h g W K ℓ n₁ d₁)

/-- S5. Many paths between p gates of each of the two rings, for all
sufficiently large channels. The second strip may cost w₁ vertices. -/
def Joining (t κ ℓ s : ℕ) : Prop :=
  ∀ n' d' : ℕ, ∃ p r c₁ q₁ n₁ d₁ w₁ : ℕ, 0 < p ∧ p < r ∧ 9 ≤ c₁ ∧
    ∀ {V : Type u} [Fintype V] {G H : SimpleGraph V} {S Z W K : Set V} {q m : ℕ}
      {f : Fin q → List V} {cell : Fin q → Set V} {net : Fin q → SimpleGraph V}
      {A : Surface S (Set.range f) m} {i : Fin q} {n d c e w N M : ℕ}
      {a : Active (net i) (cell i) Z (f i) n d} {D : Column.Rotation a.P}
      {h : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel c).rim}
      {g : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel e).rim}
      (tw : Twin a A h g W K ℓ N M) (D₀ : Column.Rotation (tw.act 0).P)
      (D₁ : Column.Rotation (tw.act 1).P) (b : tw.Cut 0 D₀ r c₁ q₁) (b' : tw.Cut 1 D₁ r c₁ q₁)
      (x : Fin p → Fin (tw.cols 0)) (y : Fin p → Fin (tw.cols 1)),
      -- The rotations come from `Active.cuts`: each disk is an annulus.
      (tw.act 0).Cuts D₀ → (tw.act 1).Cuts D₁ →
      n₁ ≤ N → d₁ ≤ M → W.ncard ≤ w → Setting t s 0 0 G S Z A cell net i a h g W K H →
      Injective x → Injective y → b.linked b' x y →
      One t κ s G S Z f cell net i m (w+w₁) n' d' a

/-- S6. A separator of the two gate rows is deleted. -/
def Parting (t ℓ s : ℕ) : Prop :=
  ∀ p r c₁ q₁ n₂ d₂ : ℕ, ∃ n₁ d₁ : ℕ,
    ∀ {V : Type u} [Fintype V] {G H : SimpleGraph V} {S Z W K : Set V} {q m : ℕ}
      {f : Fin q → List V} {cell : Fin q → Set V} {net : Fin q → SimpleGraph V}
      {A : Surface S (Set.range f) m} {i : Fin q} {n d c e N M : ℕ}
      {a : Active (net i) (cell i) Z (f i) n d} {D : Column.Rotation a.P}
      {h : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel c).rim}
      {g : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel e).rim}
      (tw : Twin a A h g W K ℓ N M) (D₀ : Column.Rotation (tw.act 0).P)
      (D₁ : Column.Rotation (tw.act 1).P) (b : tw.Cut 0 D₀ r c₁ q₁) (b' : tw.Cut 1 D₁ r c₁ q₁)
      (x : Fin p → Fin (tw.cols 0)) (y : Fin p → Fin (tw.cols 1)) (X : Set V),
      n₁ ≤ N → d₁ ≤ M → Setting t s 0 0 G S Z A cell net i a h g W K H →
      b.Division b' x y X → Nonempty (Halves tw X n₂ d₂)

/-- S7. The bound w₂ on the additional deletions, made for the exits,
does not depend on the earlier deletions. -/
def Closing (t ℓ k s : ℕ) : Prop :=
  ∀ n' d' : ℕ, ∃ n₂ d₂ w₂ : ℕ,
    ∀ {V : Type u} [Fintype V] {G H : SimpleGraph V} {S Z W K : Set V} {q m : ℕ}
      {f : Fin q → List V} {cell : Fin q → Set V} {net : Fin q → SimpleGraph V}
      {A : Surface S (Set.range f) m} {i : Fin q} {n d c e w N M : ℕ}
      {a : Active (net i) (cell i) Z (f i) n d} {D : Column.Rotation a.P}
      {h : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel c).rim}
      {g : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel e).rim}
      (tw : Twin a A h g W K ℓ N M) (X : Set V),
      Setting t s 0 0 G S Z A cell net i a h g W K H → (W ∪ X).ncard ≤ w →
      Halves tw X n₂ d₂ → Two t ℓ k s G S Z f cell net i m (w+w₂) n' d' a

end GNRS.Tiles
