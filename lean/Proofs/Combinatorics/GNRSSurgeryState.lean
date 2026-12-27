module

public import Proofs.Combinatorics.GNRSTilesActiveSlide
public import Proofs.Combinatorics.GNRSTilesReinstall
public import Proofs.Combinatorics.GNRSCylinderHost
public import Proofs.Combinatorics.GNRSCylinderLeap
public import Proofs.Combinatorics.GNRSCylinderMatching
public import Proofs.Combinatorics.GNRSSurgeryShapePress

/-!
# Patterns in an active society, and one surgery step

The induction in Kawarabayashi, Thomas and Wollan, arXiv:2010.12397,
Theorem 9.1, is run here on a whole system of cells at once. A cell
carries three upper bounds, stated on the gates of its own channel:
the number of successive thick surface patterns, the number of nested
crosses, and the number of jumps in a leap. A surgery replaces a cell
by one or two cells with a smaller triple.

This file contains definitions only. The target of the surgery files
is `Stepping` in `GNRSSurgeryTarget`.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend

universe u
variable {V : Type u} [Fintype V] {G E E' : SimpleGraph V} {M M' : List V}
  {T T' Z Z' S : Set V} {n d n' d' : ℕ}

namespace Active

/-- The part of the vertex set strictly inside row r, together with the
gates of that row. The halo l records the cut at row r. -/
abbrev region (a : Active E T Z M n d) {D : Column.Rotation a.P} {r : ℕ}
    (l : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel r).rim) : Set V :=
  l.gated (a.U.stop (r-1))

/-- Some matching with property Q is realized by disjoint connected
sets inside row r, attached to that row exactly at its gates. -/
def Routed (a : Active E T Z M n d) (r : ℕ) (Q : Family n → Prop) : Prop :=
  ∃ (D : Column.Rotation a.P) (_ : a.Cuts D)
    (l : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel r).rim) (_ : Oriented a.U r l)
    (F : Family n) (B : Chord n → Set V), Matching F ∧ Q F ∧
      Ear.Routes (internal E T) (a.region l) (a.U.stop (r-1)) F B

/-- The pattern Q does not occur at any row with s spare rows outside. -/
def Free (a : Active E T Z M n d) (s : ℕ) (Q : Family n → Prop) : Prop :=
  ∀ r, 1 ≤ r → r + s ≤ d → ¬ a.Routed r Q

/-- A crooked transaction of order k at the outermost usable circuit.
After sliding the cell to that circuit, its absence is exactly the
hypothesis of `Surface.System.central`. -/
def Turbulent (a : Active E T Z M n d) (k : ℕ) : Prop :=
  ∃ (D : Column.Rotation a.P) (_ : a.Cuts D)
    (h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel (d-1)).rim) (_ : Oriented a.U (d-1) h),
    Ear.Crooked h.rest (T ∩ h.society) (a.U.wheel (d-1)).rim.get k

end Active

/-- g successive handles or crosscaps of thickness κ, from some cut. -/
def Thick (κ g : ℕ) (F : Family n) : Prop := ∃ z, Nonempty (Successive F z g κ)

/-- A leap with k jumps at separation l among the chords of F. -/
def Leaping (l k : ℕ) (F : Family n) : Prop :=
  ∃ A B : Family n, A ⊆ F ∧ B ⊆ F ∧ Leap A B k l

/-- The child channel uses the parent's columns f j and the parent's
rows s, …, s + d'. Beyond row s + d' these columns run to row e of the
parent, where they end on the parent's gates. The field `tail` says
that the child's routes never meet these extensions, except at their
own gates. The cut at row e is part of the data, since all patterns of
the parent are read there.

The surgery has deleted W, kept K, and replaced the parent's graph by F.
The child lives in F. Its connected sets are returned to the parent by
`Press.lift`. The columns in use and all gates of row e are kept, so
by `Press.miss` a lift meets them only where the original set does. -/
structure Inside (a : Active E T Z M n d) (a' : Active E' T' Z' M' n' d')
    (f : Fin n' → Fin n) (s e : ℕ) (F : SimpleGraph V) (K : Set V) {D : Column.Rotation a.P}
    (l : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim) : Prop where
  room : s + d' < e
  sub : T' ⊆ K
  edges : internal E' T' ≤ F
  order : ∃ v, StrictMono (clock v ∘ f)
  start : ∀ i < d', ∀ j, a'.U.start i j = a.U.start (s+i) (f j)
  stop : ∀ i < d', ∀ j, a'.U.stop i j = a.U.stop (s+i) (f j)
  mid : ∀ i < d', ∀ j, a'.U.mid i j = a.U.mid (s+i) (f j)
  /-- Everything the child can reach, dropped pieces included, lies
  strictly inside row e. -/
  under : T' ∪ (T \ K) ⊆ l.coreᶜ
  gates : Set.range (a.U.stop (e-1)) ⊆ K
  columns : ∀ j, a.U.privatePath (s+1) e (f j) ⊆ K
  tail : ∀ r, 1 ≤ r → r < d' → ∀ (D' : Column.Rotation a'.P)
    (l' : Halo (internal E' T') Z' a'.K (nodes a'.L) D' (a'.U.wheel r).rim),
    Oriented a'.U r l' → ∀ j, Disjoint (a.U.privatePath (s+r) e (f j)) (T' ∩ l'.coreᶜ)

/-- Chords of the parent, realized in the old graph, that miss the lift
of every set of a child and all the child's columns. The columns count
from row s + 1, since a rotated pattern may leave the child early. -/
structure Aside {F : SimpleGraph V} {K W : Set V} (a : Active E T Z M n d)
    (p : Press (internal E T) F T K W) (T' : Set V)
    (f : Fin n' → Fin n) (s e : ℕ) (N : Family n) (B : Chord n → Set V) : Prop where
  cell : ∀ q ∈ N, ∀ A ⊆ T', Disjoint (B q) (p.lift A)
  arms : ∀ q ∈ N, ∀ j, Disjoint (B q) (a.U.privatePath (s+1) e (f j))

end GNRS.Tiles
