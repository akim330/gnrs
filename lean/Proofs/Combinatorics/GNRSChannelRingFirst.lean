import Proofs.Combinatorics.GNRSChannelRingSupport
import Proofs.Combinatorics.GNRSChannelRingGuarded
import Proofs.Combinatorics.GNRSChannelRingLift

/-!
# Starting a tiled row at an old sector

The input uses the original channel in the graph of the entire
annulus and a patch in the sector graph. Only the selected old
columns and the seams are needed in the surviving part of that
graph. Any one of the sectors can supply the new radial system.
-/

namespace GNRS.Flat.Channel.Fan
open SimpleGraph Set Disc List Tiles Depth.Strip

variable {V : Type*} {G H : SimpleGraph V} {n D a b d l k : ℕ}
  {o j : Fin n} {x y : ℕ → Fin n} {U : Channel G n D}
  {S A : Set V} {F : Set (List V)}
  {u v w z : V} {X W Y L : List V}

/-- Geometry retained when cutting a sector with two spare columns.
A denotes the sites away from the cutting columns. -/
structure Tile (U : Channel G n D) (o : Fin n) (a b d : ℕ)
    (x y : ℕ → Fin n) (H : SimpleGraph V) (S A : Set V)
    (u : V) (X : List V) (v : V) (W : List V)
    (w : V) (Y : List V) (z : V) (L : List V) : Prop where
  fan : U.Fan o a d x y
  height : a+d < b
  endrow : b ≤ D
  sub : A ⊆ S
  edges : tile G A (four u X v W w Y z L) ≤ tile H S (four u X v W w Y z L)
  keep : ∀ i, offset o (x d) ≤ offset o i → offset o i ≤ offset o (y d) →
    U.privatePath a b i ⊆ A
  seams : nodes (Depth.segment z L u) ∪ nodes (Depth.segment v W w) ⊆ A ∩ nodes (U.wheel a).rim
  first : ∀ i ≤ d, U.stop (a-1) (x i) ∈ Depth.segment z L u
  last : ∀ i ≤ d, U.stop (a-1) (y i) ∈ Depth.segment v W w
  low : nodes (Depth.segment u X v) ⊆ U.sector o a 0 (x 0) (y 0)
  high : Disjoint (U.sector o a d (x d) (y d)) (nodes (Depth.segment w Y z))

namespace Tile
variable (t : Tile U o a b d x y H S A u X v W w Y z L)
  (patch : Disc.Patch H S (four u X v W w Y z L) F)
include t patch

/-- Work on the smaller support before restoring the neighboring
radial cuts and any chords allowed by the patch. -/
theorem small :
    ∃ M : Rails (tile G A (four u X v W w Y z L)) A
      (nodes (Depth.segment z L u)) (nodes (Depth.segment v W w)) d
      (U.stop (a-1) ∘ x) (U.stop (a-1) ∘ y),
      ∀ i ≤ d, U.Arch o a i (x i) (y i) (M.path i) := by
  have rot : four u X v W w Y z L ~r four z L u X v W w Y := by
    simpa [four] using (List.isRotated_append (l := u :: (X ++ v :: (W ++ w :: Y)))
      (l' := z :: L))
  exact t.fan.rails _ (sector_sub t.height t.keep)
    (fun _ h => (t.seams (.inl h)).1) (fun _ h => (t.seams (.inr h)).1)
    (Banks.mk_four (rot.nodup_iff.mp patch.nd)).apart t.first t.last

/-- A further sector of the ring supplies horizontal rails only. -/
theorem rails :
    ∃ M : Rails (tile H S (four u X v W w Y z L)) S
      (nodes (Depth.segment z L u)) (nodes (Depth.segment v W w)) d
      (U.stop (a-1) ∘ x) (U.stop (a-1) ∘ y),
      (∀ i ≤ d, U.Arch o a i (x i) (y i) (M.path i)) ∧
      ∀ i, 0 < i → i ≤ d → Disjoint (nodes (M.path i)) (Tiles.shores u X v w Y z) := by
  obtain ⟨M,h⟩ := t.small patch
  exact ⟨M.lift t.sub t.edges,h,fun i p q => t.fan.shores p q (h i q) t.low t.high⟩

/-- The first sector of a ring also supplies the radial window.
A central original column meets the lower side and the upper side
at the two corresponding gates. -/
theorem start [Finite V]
    (hk : 4 ≤ k) (lo : offset o (x 0) < l) (hi : l+k ≤ offset o (y 0)) (pos : 0 < d)
    (left : offset o (x 0) < offset o j) (right : offset o j < offset o (y 0))
    (first : U.stop (a-1) j ∈ Depth.segment u X v)
    (last : U.stop (b-1) j ∈ Depth.segment w Y z) :
    ∃ M : Tiled (tile H S (four u X v W w Y z L)) S u X v W w Y z L d k
      (U.stop (a-1) ∘ x) (U.stop (a-1) ∘ y),
      M.Protected ∧ (∀ i ≤ d, U.Arch o a i (x i) (y i) (M.rails.path i)) ∧
      M.window.block = (fun r i => (U.wheel (a+r)).block (pick o l i)) ∧
      M.window.start = (fun r i => U.start (a+r) (pick o l i)) ∧
      M.window.stop = (fun r i => U.stop (a+r) (pick o l i)) ∧
      M.window.mid = (fun r i => U.mid (a+r) (pick o l i)) := by
  obtain ⟨M,h⟩ := t.small patch
  have inside := sector_sub t.height t.keep
  have seams := t.seams.trans Set.inter_subset_right
  obtain ⟨p,q⟩ := t.fan.incl (Nat.zero_le _) le_rfl
  have keep := t.keep j (p.trans left.le) (right.le.trans q)
  let N := Fan.window lo hi t.fan M h inside seams hk lo hi
  have safe : Guard N (nodes (Depth.segment u X v)) (nodes (Depth.segment w Y z)) :=
    t.fan.guard M h inside seams hk lo hi t.low t.high pos t.height t.endrow
      left right keep first last
  exact ⟨Tiled.single patch (M.lift t.sub t.edges) (N.lift t.sub t.edges),
    safe.lift t.sub t.edges,h,rfl,rfl,rfl,rfl⟩

#print axioms small
#print axioms rails
#print axioms start

end Tile
end GNRS.Flat.Channel.Fan
