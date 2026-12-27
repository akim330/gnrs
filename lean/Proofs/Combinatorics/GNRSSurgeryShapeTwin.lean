module

public import Proofs.Combinatorics.GNRSSurgeryShapeStrip
public import Proofs.Combinatorics.GNRSStripEntry
public import Proofs.Combinatorics.GNRSTilesReinstall

/-!
# Two rings on one society

After a planar strip has been glued to the bare surface there are two
new openings, but the remaining graph is still one society T₂. Each
opening has its own protected ring. This is recorded by two values of
`Active` with the same graph and the same society. In particular all
cuts of either channel are made in the common graph, as required by
`Flat.ThreeCuts.split` and `Flat.ThreeCuts.biclique`.

The columns of both rings are columns of the parent. Read from the cut
v they are separated by the two banks of the strip. The strip supplies
parallel chords `arm` on the parent's gates at row e.

This file contains definitions only.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend Strip

universe u
variable {V : Type u} [Fintype V]

/-- The effect of a compression of cell i on the whole system. The
surface and all other cells are unchanged. -/
structure Base (t : ℕ) (G : SimpleGraph V) (S Z : Set V) {q m : ℕ} {f : Fin q → List V}
    (A : Surface S (Set.range f) m) (cell : Fin q → Set V) (net : Fin q → SimpleGraph V)
    (i : Fin q) (W K : Set V) (H : SimpleGraph V) : Prop where
  rim : nodes (f i) ⊆ K
  clean : Disjoint S (Z ∪ W)
  sys : Surface.System H (Z ∪ W) A (Function.update cell i K)
    (Function.update net i (pressed (net i) (cell i) W K))
  faith : Faithful H (Z ∪ W) (Function.update cell i K)
    (Function.update net i (pressed (net i) (cell i) W K))
  supp : Supported H (unionCells S (Function.update cell i K) ∪ (Z ∪ W))
  no : NoBiclique H (Z ∪ W) t
  back : Returns G S H S (Z ∪ W)

variable {E : SimpleGraph V} {T Z S : Set V} {q m n d : ℕ} {f : Fin q → List V} {i : Fin q}

/-- The side of a band which contains the cut v. -/
def Before {N : Family n} {k : ℕ} (v : Fin n) (R : Bend.Row N v k) (x : Fin n) : Prop :=
  (∀ t, clock v x < clock v (R.x t)) ∨ ∀ t, clock v (R.y t) < clock v x

/-- The other side of the band, between its two banks. -/
def Amid {N : Family n} {k : ℕ} (v : Fin n) (R : Bend.Row N v k) (x : Fin n) : Prop :=
  ∀ t, clock v (R.x t) < clock v x ∧ clock v x < clock v (R.y t)

/-- The common state of the two openings after a planar strip. Here c
is the row at which the transaction N is remembered and e the row at
which the parent's gates are read. -/
structure Twin (a : Active E T Z (f i) n d) (A : Surface S (Set.range f) m)
    {D : Column.Rotation a.P} {c e : ℕ}
    (h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim)
    (g : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim)
    (W K : Set V) (ℓ n₁ d₁ : ℕ) where
  trim : Shrink E T W K
  /-- The surface with both openings, and the society they share. -/
  S' : Set V
  r : Fin 2 → List V
  surf : Surface S' (Set.range r ∪ others f i) (m+1)
  /-- The new surface avoids all deleted and exceptional vertices. -/
  clean : Disjoint S' (Z ∪ W)
  T₂ : Set V
  E₂ : SimpleGraph V
  step : Advance (A.reindex (others_eq f i)) K (pressed E T W K) surf T₂ ∅ E₂
  window : Window S' T₂ (Set.range r) (others f i)
  sep : Strip.Separate (r 0) (r 1)
  /-- The two rings. -/
  cols : Fin 2 → ℕ
  deep : Fin 2 → ℕ
  act : ∀ j, Active E₂ T₂ (Z ∪ W) (r j) (cols j) (deep j)
  many : ∀ j, n₁ ≤ cols j
  depth : ∀ j, d₁ ≤ deep j
  dis : Disjoint (act 0).K (act 1).K
  /-- Position of each ring in the parent. -/
  col : ∀ j, Fin (cols j) → Fin n
  base : Fin 2 → ℕ
  place : ∀ j, Inside a (act j) (col j) (base j) e (pressed E T W K) K g
  /-- Each ring uses the whole block of the parent at each of its columns,
  as part of its own block there.
  This allows its first rows to be dropped later, whatever rotation is
  chosen for the smaller ring. -/
  blocks : ∀ j, ∀ i < deep j, ∀ x,
    nodes ((a.U.wheel (base j+i)).block (col j x)) ⊆ nodes (((act j).U.wheel i).block x)
  /-- The transaction at row c and its planar subfamily in the strip. -/
  N : Family n
  B : Chord n → Set V
  crooked : Bend.Crooked N
  routes : Ear.Routes (internal E T) (a.region h) (a.U.stop (c-1)) N B
  v : Fin n
  k : ℕ
  pos : 0 < k
  band : Bend.Row N v k
  down : band.Down
  mono : ∀ j, StrictMono (clock v ∘ col j)
  lead : ∀ x t, clock v (col 0 x) < clock v (band.x t)
  mid : ∀ x t, clock v (band.x t) < clock v (col 1 x)
  back : ∀ x t, clock v (col 1 x) < clock v (band.y t)
  /-- If nothing was deleted, a route with an end off the strip has both
  ends off the strip, and its kept part lies in the society away from
  the surface. It may still pass from one side of the strip to the other,
  for example around a handle. Such a route is excluded only after the
  two rings have been separated. Nothing is said about chords lying
  between two chords of the band. -/
  rest : W = ∅ → ∀ p ∈ N, ∀ x ∈ p, (Before v band x ∨ Amid v band x) →
    (∀ y ∈ p, Before v band y ∨ Amid v band y) ∧ B p ∩ K ⊆ T₂ \ S'
  /-- The parent's columns carry the ends off the strip to the bare rims,
  in order. Here o is the row at which the strip is glued. The order on
  the near rims would not be enough, since one of two routes which
  alternate there may run through the ring. -/
  reach : ∃ o, c < o ∧ o ≤ d ∧ ∃ R : Fin 2 → List V, (∀ j, Same (r j) (R j)) ∧
    (∀ x, Marked N x → Before v band x → a.U.stop (o-1) x ∈ R 0) ∧
    (∀ x, Marked N x → Amid v band x → a.U.stop (o-1) x ∈ R 1) ∧
    (∀ x, Marked N x → (Before v band x ∨ Amid v band x) →
      a.U.privatePath c o x ⊆ T₂ ∧ Disjoint (a.U.column c o x) S') ∧
    ∀ j x y, Marked N x → Marked N y → a.U.stop (o-1) x ∈ R j → a.U.stop (o-1) y ∈ R j →
      clock v x < clock v y → List.Sublist [a.U.stop (o-1) x,a.U.stop (o-1) y] (R j)
  /-- The parallel chords carried by the strip on the parent's gates. -/
  pick : Fin ℓ → Fin k
  inc : StrictMono pick
  arm : Chord n → Set V
  arms : Ear.Routes (internal E T) (a.region g) (a.U.stop (e-1))
    (Finset.univ.image fun j => ({band.x (pick j),band.y (pick j)} : Chord n)) arm
  /-- The arms are built from lifts of bars and kept columns, so they
  avoid the deleted vertices. -/
  free : ∀ q ∈ (Finset.univ.image fun j => ({band.x (pick j),band.y (pick j)} : Chord n)),
    Disjoint (arm q) W
  aside : ∀ j, Aside a trim.press T₂ (col j) (base j) e
    (Finset.univ.image fun j => ({band.x (pick j),band.y (pick j)} : Chord n)) arm
  /-- A deleted vertex joins the two near rims off both rings. -/
  bypass : ∀ z ∈ W, ∃ x y Q, Earlier (internal E₂ T₂) (internal E₂ T₂ ⊔ internal E T) z
    (Z ∪ W) (act 0).K (act 1).K (nodes (act 0).L) (nodes (act 1).L) x y Q

namespace Twin
variable {a : Active E T Z (f i) n d} {A : Surface S (Set.range f) m}
    {D : Column.Rotation a.P} {c e : ℕ}
    {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
    {g : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim}
    {W K : Set V} {ℓ n₁ d₁ : ℕ}

/-- The parallel chords of the strip. -/
abbrev rungs (tw : Twin a A h g W K ℓ n₁ d₁) : Family n :=
  Finset.univ.image fun j => ({tw.band.x (tw.pick j),tw.band.y (tw.pick j)} : Chord n)

/-- Three cuts on ring j in the common graph, as used for the test of
the connectivity between the two rings. -/
abbrev Cut (tw : Twin a A h g W K ℓ n₁ d₁) (j : Fin 2)
    (D' : Column.Rotation (tw.act j).P) (r s q : ℕ) :=
  ThreeCuts (internal tw.E₂ tw.T₂) (Z ∪ W) (tw.act j).K (nodes (tw.act j).L) D'
    (tw.act j).U r s q

end Twin
end GNRS.Tiles
