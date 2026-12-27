module

public import Proofs.Combinatorics.GNRSSurgeryTarget
public import Proofs.Combinatorics.GNRSTilesStrip
public import Proofs.Combinatorics.GNRSStripFinal
public import Proofs.Combinatorics.GNRSStripGaps
public import Proofs.Combinatorics.GNRSChannelRingReserve

/-!
# The first strip of a surgery

`Rung` is a rectangular disk crossing a society C. It meets the rim R
of C in its two horizontal sides, and only its two vertical sides have
edges to the rest of C. Bars with indices l+1, …, l+k run through it.

`Extract` is the state after the first extraction in an active cell. The
strip lies inside row c and ends on the wheel of that row. The cell has
already been compressed, so all edges are edges of `pressed`.
The entire crooked transaction is remembered at the same gates. It is
needed when nothing has been deleted, since then each side of a planar
strip must contain a cross.

This file contains definitions only.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend Strip

universe u
variable {V : Type u}

/-- A rectangle with k numbered bars, crossing the society C from rim
to rim. The corners are the pins with numbers l and l+k+1. -/
structure Rung (P : SimpleGraph V) (C R : Set V) (l k : ℕ)
    (pin : Bool → ℕ → V) (bar : ℕ → Set V) where
  box : Corners V
  T : Set V
  X : List V
  Y : List V
  ladder : Ladder P T (box.box X Y) l (l+k+1) pin bar
  sub : T ⊆ C
  meet : T ∩ R = box.seams
  exit : ∀ x ∈ T, ∀ y ∈ C \ T, P.Adj x y → x ∈ box.fronts X Y
  a : box.a = pin true l
  b : box.b = pin true (l+k+1)
  c : box.c = pin false (l+k+1)
  r : box.r = pin false l

variable [Fintype V] {E : SimpleGraph V} {M : List V} {T Z : Set V} {n d : ℕ}

/-- A strip with k bars inside row c of an active cell. The flag rev is
true for a planar strip and false for a crosscap. -/
structure Extract (a : Active E T Z M n d) {D : Column.Rotation a.P} {c : ℕ}
    (h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim)
    (W K : Set V) (rev : Bool) (k room : ℕ) where
  trim : Shrink E T W K
  /-- Everything from wheel c outward is kept. -/
  core : h.core ⊆ K
  /-- The whole crooked transaction, ending on the gates of row c. -/
  N : Family n
  B : Chord n → Set V
  crooked : Bend.Crooked N
  routes : Ear.Routes (internal E T) (a.region h) (a.U.stop (c-1)) N B
  /-- The monotone subfamily from which the strip was selected. -/
  o : Fin n
  w : ℕ
  row : Bend.Row N o w
  sorted : Channel.Sorted o row.y rev
  /-- Unused columns in both gaps, to be used by the new channels. -/
  wide : row.Room room
  l : ℕ
  first : 0 < l
  last : l+k+2 < w
  pin : Bool → ℕ → V
  block : Bool → ℕ → List V
  upper : a.U.Assigned c row.x false (pin true) (block true)
  lower : a.U.Assigned c row.y rev (pin false) (block false)
  bar : ℕ → Set V
  /-- Only edges of the remaining graph are used here. An edge of the
  protected ring may join two distant vertices of wheel c. -/
  rung : Rung (pressed h.rest (T ∩ h.society) W (K ∩ h.society)) (K ∩ h.society)
    (nodes (a.U.wheel c).rim) l k pin bar
  /-- A bar is part of a route. The whole route may leave the strip
  through a deleted vertex, and it may have other branches. -/
  trace : ∀ j (jw : j < w), l < j → j < l+k+1 →
    bar j ⊆ B {row.x ⟨j,jw⟩,row.y ⟨j,jw⟩}
  /-- The two gaps of the rim. -/
  A : List V
  A' : List V
  long : 0 < A.length
  long' : 0 < A'.length
  order : Same (a.U.wheel c).rim (if rev then
      Depth.Strip.four rung.box.a rung.box.U rung.box.b A rung.box.c rung.box.O rung.box.r A'
    else Depth.Strip.four rung.box.a rung.box.U rung.box.b A
      rung.box.r rung.box.O.reverse rung.box.c A')
  /-- Each deleted vertex joins the two gaps of a planar strip by a path
  off the strip which uses only kept vertices otherwise. -/
  bypass : rev = true → ∀ z ∈ W, ∃ x ∈ A, ∃ y ∈ A', ∃ Q,
    Line (internal E T) x y Q ∧ z ∈ Q ∧ nodes Q ⊆ insert z (K ∩ h.society) ∧
      nodes Q ∩ nodes (a.U.wheel c).rim = {x,y} ∧ Disjoint (nodes Q) rung.T

end GNRS.Tiles
