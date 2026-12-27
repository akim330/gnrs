import Proofs.Combinatorics.GNRSDepthExterior
import Proofs.Combinatorics.GNRSStructureSide

/-!
# From a flat disk with bounded exterior depth to a local piece

The compression of the disk preserves every perimeter vertex.
Consequently the central bag hits every column of a prescribed
cylinder, and the original tracking hypothesis bounds the number
of requested vertices in each discarded component. The bounds
depend only on the apex allowance and the exterior transaction
threshold, with no constraint on the size of the disk.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

open Structure
variable {G H : SimpleGraph V} {Z D S C : Set V} {a n k : ℕ}
  {f : Fin n → V} {x y : V}


/-- Each complete column meets its original port. -/
theorem cylinder_hits {m : ℕ} {M : Grid.Model H m} (c : Flat.Cylinder D f M) :
    3 ≤ n ∧ Hits M (Set.range f) := by
  obtain ⟨j,hj,h⟩ := c.order
  have size := c.size
  have sub : m ≤ n := by simpa using Fintype.card_le_of_injective j hj.injective
  let z : Fin m := ⟨0,by omega⟩
  exact ⟨by omega,fun _ t => ⟨z,.inr ⟨_,h z rfl t,Set.mem_range_self _⟩⟩⟩

/-- The full boundary stays in the base after the two-path
compression. In particular it remains available for the hit test. -/
theorem disk_patch [Finite V] (d : Flat.Disk G Z D f H) (long : 3 ≤ n)
    (apex : Z.ncard ≤ a) (depth : Bounded (outside G Z D H) f k) :
    ∃ P : Patch G a 0 1 k, P.Z = Z ∧ Set.range f ⊆ P.Y ∧ P.Y ⊆ D := by
  obtain ⟨S,sub,sd,small,F,h⟩ := d.plane.patch d.distinct d.inside long
  have b : Boundary G Z D f H := d.closed
  exact ⟨b.realize h sd small apex depth,rfl,sub,sd⟩

/-- Any bounded-depth cellular patch hitting the tracked crosses
gives a local piece, with the exact uniform parameters. -/
theorem local_piece [Fintype V] {g p m r : ℕ} {X : Set V} {M : Grid.Model H m}
    (P : Patch G a g p k) (linked : Grid.WellLinked G X) (track : Flat.Tracks G M X r)
    (hit : Hits M (P.Y ∪ P.Z))
    (order : a + max 3 (2*(k-1)+1) < r) (size : 2*r ≤ X.ncard) :
    ∃ B K, LocalPiece G Set.univ X (a + max 3 (2*(k-1)+1)) a g p (2*(k-1)+2) B K := by
  obtain ⟨B,K,sub,good,covers,flaps⟩ := P.center
  refine ⟨B,K,local_of_hits linked track (hit.mono sub) order size good covers ?_⟩
  intro C hc
  obtain ⟨clique,count,_⟩ := flaps C hc
  exact ⟨clique,count⟩

/-- No planarity condition is imposed on the outside graph. A
bound on its transactions across the ports suffices. -/
theorem bounded_disk [Fintype V] {m r : ℕ} {X : Set V} {M : Grid.Model H m}
    (d : Flat.Disk G Z D f H) (c : Flat.Cylinder D f M)
    (apex : Z.ncard ≤ a) (depth : Bounded (outside G Z D H) f k)
    (linked : Grid.WellLinked G X) (track : Flat.Tracks G M X r)
    (order : a + max 3 (2*(k-1)+1) < r) (size : 2*r ≤ X.ncard) :
    ∃ B K, LocalPiece G Set.univ X (a + max 3 (2*(k-1)+1)) a 0 1 (2*(k-1)+2) B K := by
  obtain ⟨long,hit⟩ := cylinder_hits c
  obtain ⟨P,_,sub,_⟩ := disk_patch d long apex depth
  exact local_piece P linked track (hit.mono (sub.trans Set.subset_union_left)) order size

#print axioms cylinder_hits
#print axioms disk_patch
#print axioms local_piece
#print axioms bounded_disk

end GNRS.Depth
