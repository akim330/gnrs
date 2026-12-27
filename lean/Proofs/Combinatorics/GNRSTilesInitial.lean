import Proofs.Combinatorics.GNRSTilesTogether
import Proofs.Combinatorics.GNRSCylinderProtected

/-!
# The initial compressed disk has biconnected support

In the topological graph the old port perimeter is completed.
This gives precisely the tile graph of the compressed disk.
The physical host graph used for minors retains only real edges.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set Round Depth

variable {V : Type*} {n p d t a : ℕ} {G H P : SimpleGraph V} {D K S C Z R : Set V}
  {f : Fin p → V} {x y z : V} {i j k : Fin n} {r s : ℕ}
  {F : Set (List V)}

namespace Disk

variable (w : Disc.Patch (Disc.torso G (D \ K)) K (List.ofFn f) F)
include w

theorem planeGraph_eq_tile :
    planeGraph G K D f = Tiles.tile (Disc.torso G (D \ K)) K (List.ofFn f) := by
  ext x y
  constructor
  · rintro ⟨⟨ne,h|h⟩,hx,hy⟩
    · exact .inl ⟨h,hx,hy⟩
    exact .inr ⟨ne,h⟩
  rintro (⟨h,hx,hy⟩|⟨ne,h⟩)
  · exact ⟨Circle.contains h,hx,hy⟩
  exact ⟨⟨ne,.inr h⟩,w.inside h.left,w.inside h.right⟩

theorem biconnected : Tiles.Biconnected (planeGraph G K D f) K := by
  rw [planeGraph_eq_tile w]
  exact Tiles.Biconnected.single w

theorem tile_disk [Finite V] : Tiles.Disk (planeGraph G K D f) K (List.ofFn f) := by
  rw [planeGraph_eq_tile w]
  exact ⟨w.nd,w.long,Polygons.initial w,fun _ _ => Tiles.sides w⟩

end Disk

variable [Fintype V] {N : Grid.Model G n}

/-- The protected-nest construction with the two extra properties
needed for further cuts in the topological graph. -/
theorem Disk.protected_biconnected (b : Disk G Z D f G) (c : Cylinder D f N)
    (apex : Z.ncard ≤ a) (ex : ¬ Problem.Minor (⊤ : SimpleGraph (Fin t)) G)
    (room : d+2 ≤ n) :
    ∃ (H P : SimpleGraph V) (K T : Set V) (D₀ : Column.Rotation P) (U : Channel P n d),
      Compression G H T (a+3) ∧ Surface.NoBiclique H Z t ∧
      Nest H Z K (Set.range f) D₀ U ∧ Tiles.Biconnected P K ∧
      Tiles.Disk P K (List.ofFn f) ∧
      ∀ r ≤ d, nodes (U.wheel r).rim ⊆ T ∧ Structure.Hits N (nodes (U.wheel r).rim) := by
  obtain ⟨K,keep,sub,small,F,w⟩ := b.plane.patch b.distinct b.inside (cylinder_hits c).1
  obtain ⟨compression,exclude⟩ := b.protect sub small w apex ex
  obtain ⟨D₀⟩ := Disk.rotation w
  let M : Drum (Disk.planeGraph G K D f) K f n (n-1) :=
    (c.project keep small).rebase (fun _ _ => Disk.edge)
  obtain ⟨U,fit⟩ := M.channel D₀ c.size (show d+1 ≤ n-1 by omega)
  refine ⟨_,_,_,_,D₀,U,compression,exclude,fit.nest (b.casing sub w) D₀,
    Disk.biconnected w,Disk.tile_disk w,?_⟩
  intro r hr
  have u := fit.trace r hr
  refine ⟨fun _ hx => .inl (.inl (u.inside (by omega) hx)),?_⟩
  intro _ j
  have x := ((U.wheel r).line j).start
  exact ⟨c.row r,.inr ⟨_,(u _ x).1,(U.wheel r).sub _ x⟩⟩

#print axioms Disk.planeGraph_eq_tile
#print axioms Disk.biconnected
#print axioms Disk.tile_disk
#print axioms Disk.protected_biconnected

end GNRS.Flat
