import Proofs.Combinatorics.GNRSTilesSeam

/-!
# The labelled graph of a row of tiles

Only adjacencies between original labels enter the row graph.
This permits duplicate interior chords at the seams. Surface
gluing can subdivide one of two copies, leaving all adjacencies
between original vertices intact.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Depth Depth.Strip

universe u
variable {V : Type u} {G H : SimpleGraph V}
  {L M N W U O X Y : List V} {a b c d x y e f : V}
  {S T : Set V} {F : Set (List V)}

/-- The graph of a single tile, with its perimeter completed.
Outside the support all original labels are isolated. -/
def tile (G : SimpleGraph V) (S : Set V) (L : List V) : SimpleGraph V where
  Adj x y := (Steiner.internal G S).Adj x y ∨ (x ≠ y ∧ Border L x y)
  symm := ⟨fun _ _ e => e.imp Adj.symm (fun h => ⟨h.1.symm,h.2.symm⟩)⟩
  loopless := ⟨fun _ e => e.elim (fun h => h.ne rfl) (fun h => h.1 rfl)⟩

theorem tile_adj (nd : L.Nodup) :
    (tile G S L).Adj x y ↔ G.Adj x y ∧ x ∈ S ∧ y ∈ S ∨ Border L x y :=
  ⟨fun h => h.imp_right And.right,fun h => h.imp_right (fun e => ⟨e.ne nd,e⟩)⟩

/-- The sides of the face polygons are precisely the tile edges. -/
theorem sides (D : Disc.Patch G S L F) :
    Side (polygons F) x y ↔ (tile G S L).Adj x y := by
  rw [tile_adj D.nd]
  constructor
  · intro e
    obtain ⟨hx,hy⟩ := Polygons.touches D e
    rcases Polygons.incidence.mp e with h|h
    · exact ((D.uses _ _).mp h).2.2.1.imp (fun k => ⟨k,hx,hy⟩) Or.inl
    exact ((D.uses _ _).mp h).2.2.1.imp (fun k => ⟨k.symm,hx,hy⟩) Or.inr
  rintro (⟨e,hx,hy⟩|e)
  · exact Polygons.actual D hx hy e
  exact ((Polygons.border D).mpr e).side

/-- A planar surface with one exposed circuit. -/
structure Disk (G : SimpleGraph V) (S : Set V) (L : List V) : Prop where
  nd : L.Nodup
  long : 3 ≤ L.length
  model : ∃ A : Surface S {L} 1, ∀ x y, A.Edge x y ↔ G.Adj x y

namespace Disk
variable (D : Disk G S L)
include D

theorem inside : nodes L ⊆ S := by
  obtain ⟨A,_⟩ := D.model
  exact Strip.listed A (Set.mem_singleton _) ((by decide : 2 ≤ 3).trans D.long)

theorem boundary (e : Border L x y) : G.Adj x y := by
  obtain ⟨A,h⟩ := D.model
  exact (h x y).mp (A.listed (rim_one.mpr e))

/-- Positions can be listed starting anywhere on either orientation. -/
theorem reorder (h : Surface.Same L M) : Disk G S M := by
  obtain ⟨A,edges⟩ := D.model
  have same (x y : V) : Rim {L} x y ↔ Rim {M} x y := by
    rw [rim_one,rim_one]
    exact ⟨h.side,h.symm.side⟩
  exact ⟨h.simple D.nd,D.long.trans_eq h.size,A.reorder same,edges⟩

omit D
variable [Finite V]

/-- Attach a disk and retain its full set of labelled edges. -/
theorem append (old : Disk G S (two a W b O))
    (D : Disc.Patch H T (two a U b W.reverse) F)
    (meet : S ∩ T = nodes (Depth.segment a W b))
    (first : 0 < O.length) (second : 0 < U.length) :
    Disk (G ⊔ tile H T (two a U b W.reverse)) (S ∪ T) (two a U b O) := by
  obtain ⟨A,edges⟩ := old.model
  obtain ⟨nd,join⟩ := seam old.nd D.nd old.inside D.inside meet first second
  obtain ⟨B,h⟩ := A.sew D join (show 1+1 = 1+1 from rfl)
  refine ⟨nd,by simp [two]; omega,B,?_⟩
  intro x y
  rw [h,edges,sides D]
  rfl

end Disk

/-- A row has a lower side from a to b, a right seam from b to c,
an upper side from c to d and a left seam from d to a. -/
abbrev Row (G : SimpleGraph V) (S : Set V) (a : V) (U : List V)
    (b : V) (W : List V) (c : V) (O : List V) (d : V) (L : List V) :=
  Disk G S (four a U b W c O d L)

/-- Start a row at any tile. -/
theorem Row.single [Finite V] (D : Disc.Patch G S (four a U b W c O d L) F) :
    Row (tile G S (four a U b W c O d L)) S a U b W c O d L :=
  ⟨D.nd,D.long,Polygons.initial D,fun _ _ => sides D⟩

#print axioms tile
#print axioms tile_adj
#print axioms sides
#print axioms Disk
#print axioms Disk.inside
#print axioms Disk.boundary
#print axioms Disk.reorder
#print axioms Disk.append
#print axioms Row
#print axioms Row.single

end GNRS.Tiles
