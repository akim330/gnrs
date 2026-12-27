import Proofs.Combinatorics.GNRSChannelRingRetain
import Proofs.Combinatorics.GNRSChannelRingLength
import Proofs.Combinatorics.GNRSChannelRingRowChoice
import Proofs.Combinatorics.GNRSChannelRingSpacing
import Proofs.Combinatorics.GNRSCylinderDirection

/-!
# The long sector of an annulus

Take the closed part of a channel between two rows a and b. Cut it along
two spare columns. The strip lands inside the short sector. The long
sector goes around the rest of the annulus. It carries the rails of the
new ring, and also the columns of the new channel.

`Lune` collects the two cuts and the five marked arcs of the outer rim.
The first annulus supplies rails with a window of columns. The second one
supplies rails only.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set Round Depth List Column Channel Channel.Fan

variable {V : Type*} [Fintype V] {G P : SimpleGraph V} {Z K R : Set V} {n d a b q : ℕ}
  {D : Column.Rotation P} {U : Channel P n d} {o : Fin n} {X Y : Bank n}

/-- The long sector between rows a and b, from the spare column of X to
the spare column of Y in the order read from o. -/
structure Lune (l : Halo G Z K R D (U.wheel a).rim) (h : Halo G Z K R D (U.wheel b).rim)
    (conn : Tiles.Biconnected P K) (o : Fin n) (q : ℕ) (X Y : Bank n) where
  A : List V
  B : List V
  O : List V
  I : List V
  M : List V
  N : List V
  cuts : (l.sheet conn).Cuts (h.sheet conn) (U.start a X.spare) (U.start a Y.spare)
    (U.stop (b-1) X.spare) (U.stop (b-1) Y.spare) A B O I M N
  split : (l.sheet conn).Split (h.sheet conn) cuts.sheet cuts.flip.sheet
  west : nodes (Depth.segment (U.start a X.spare) M (U.stop (b-1) X.spare)) ⊆
    U.privatePath a b X.spare
  east : nodes (Depth.segment (U.start a Y.spare) N (U.stop (b-1) Y.spare)) ⊆
    U.privatePath a b Y.spare
  span : U.SpanAt a A X.outer X.inner Y.inner Y.outer
  banks : Banks U o a q X Y
  low : a+q < b
  high : b < d
  fit : U.band a (b-a) ⊆ (l.sheet conn).zone (h.sheet conn)

/-- Two spare columns cut off a long sector. -/
theorem Oriented.lune {l : Halo G Z K R D (U.wheel a).rim} {h : Halo G Z K R D (U.wheel b).rim}
    (o₂ : Oriented U b h) (u : Nest G Z K R D U) (o₁ : Oriented U a l)
    (conn : Tiles.Biconnected P K) (ha : 2 ≤ a) (ab : a+q < b) (bd : b < d)
    (f : Banks U o a q X Y) : Nonempty (Lune l h conn o q X Y) := by
  have ne : X.spare ≠ Y.spare := fun e => f.ij.ne (congrArg (offset o) e)
  obtain ⟨A,B,O,I,M,N,r,s,w,e⟩ := o₂.sectors u o₁ conn ha (by omega) bd ne
  obtain ⟨p⟩ := f.choose_span r.outer (by omega)
  exact ⟨⟨A,B,O,I,M,N,r,s,w,e,p,f,ab,bd,o₂.band_zone u o₁ conn (by omega) (by omega) bd.le⟩⟩

namespace Lune
variable {l : Halo G Z K R D (U.wheel a).rim} {h : Halo G Z K R D (U.wheel b).rim}
  {conn : Tiles.Biconnected P K} (s : Lune l h conn o q X Y)

/-- The closed sector and its graph. -/
abbrev face : Set V := s.cuts.sheet.face
abbrev graph : SimpleGraph V := s.cuts.sheet.graph

/-- The far side, along both spare columns and the inner wheel. -/
abbrev far : List V := U.sectorTop a b X.spare Y.spare s.O s.M s.N s.span

/-- The rails of the new ring in the first annulus, with a window of
consecutive columns. -/
theorem first {w m : ℕ} (pos : 0 < q) (hw : 4 ≤ w) (lo : offset o X.inner < m)
    (hi : m+w ≤ offset o Y.inner) :
    ∃ T : Tiles.Tiled (Tiles.tile s.graph s.face
        (U.markedRim a b X.spare Y.spare s.O s.M s.N s.span)) s.face
      (U.stop (a-1) X.inner) s.span.lower (U.stop (a-1) Y.inner) s.span.right
      (U.stop (a-1) Y.outer) s.far (U.stop (a-1) X.outer) s.span.left q w
      (U.stop (a-1) ∘ X.rail) (U.stop (a-1) ∘ Y.rail),
      T.Protected ∧
      (∀ v ≤ q, U.Arch o a v (X.rail v) (Y.rail v) (T.rails.path v)) ∧
      (∀ v ≤ q, ∀ u, T.window.block v u = (U.wheel (a+v)).block (pick o m u)) ∧
      T.window.start = (fun v u => U.start (a+v) (pick o m u)) ∧
      T.window.stop = (fun v u => U.stop (a+v) (pick o m u)) ∧
      T.window.mid = (fun v u => U.mid (a+v) (pick o m u)) :=
  s.banks.start s.cuts s.span s.split s.fit s.low s.high.le s.west s.east conn pos hw lo hi

/-- The rails of the new ring in the second annulus. -/
theorem second : ∃ T : Tiles.Traversal s.graph s.face
      (U.stop (a-1) X.inner) s.span.lower (U.stop (a-1) Y.inner) s.span.right
      (U.stop (a-1) Y.outer) s.far (U.stop (a-1) X.outer) s.span.left q
      (U.stop (a-1) ∘ X.rail) (U.stop (a-1) ∘ Y.rail),
      ∀ v ≤ q, U.Arch o a v (X.rail v) (Y.rail v) (T.rails.path v) :=
  s.banks.traversal s.cuts s.span s.split s.fit s.low s.high.le s.west s.east conn

#print axioms Oriented.lune
#print axioms first
#print axioms second
end Lune
end GNRS.Flat
