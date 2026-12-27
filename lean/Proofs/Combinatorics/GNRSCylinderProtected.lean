import Proofs.Combinatorics.GNRSCylinderNest

/-!
# The simultaneous collar and its lift to the original graph

A circuit in any retained row meets every original column.
Subsequent work can therefore choose its depth after looking at
the exterior. All the marked intersections survive restoration
of the old pieces with at most three attachments.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set Round Depth

variable {V : Type*} {n p d t a : ℕ} {G H P : SimpleGraph V} {D K S C Z R : Set V}
  {f : Fin p → V} {x y z : V} {i j k : Fin n} {r s : ℕ}
  {F : Set (List V)}

namespace Drum

variable (M : Drum H K f n d)

/-- Change only the available edges on the retained vertices.
This is used to add the old perimeter for the planarity proof. -/
def rebase (add : ∀ ⦃x y⦄, x ∈ K → y ∈ K → H.Adj x y → P.Adj x y) :
    Drum P K f n d where
  cell := M.cell
  inside := M.inside
  conn r hr j := (M.conn r hr j).mono
    (fun u v e => add (M.inside _ hr j u.property) (M.inside _ hr j v.property) e)
  sep := M.sep
  across r hr i j h := by
    obtain ⟨x,hx,y,hy,e⟩ := M.across r hr i j h
    exact ⟨x,hx,y,hy,add (M.inside _ hr i hx) (M.inside _ hr j hy) e⟩
  along r hr j := by
    obtain ⟨x,hx,y,hy,e⟩ := M.along r hr j
    exact ⟨x,hx,y,hy,add (M.inside _ (by omega) j hx) (M.inside _ hr j hy) e⟩
  order := M.order
  deep := M.deep

end Drum

variable [Fintype V] {N : Grid.Model G n}

/-- The collar is protected at both ends of the argument. The
same excluded biclique order will work throughout, and the old
flaps can be restored at cost at most three beyond the apices. -/
theorem Disk.protected_nest (b : Disk G Z D f G) (c : Cylinder D f N)
    (apex : Z.ncard ≤ a) (ex : ¬ Problem.Minor (⊤ : SimpleGraph (Fin t)) G)
    (room : d+2 ≤ n) :
    ∃ (H P : SimpleGraph V) (K T : Set V) (D₀ : Column.Rotation P) (U : Channel P n d),
      Compression G H T (a+3) ∧ Surface.NoBiclique H Z t ∧
      Nest H Z K (Set.range f) D₀ U ∧
      ∀ r ≤ d, nodes (U.wheel r).rim ⊆ T ∧ Structure.Hits N (nodes (U.wheel r).rim) := by
  obtain ⟨K,keep,sub,small,F,w⟩ := b.plane.patch b.distinct b.inside (cylinder_hits c).1
  obtain ⟨compression,exclude⟩ := b.protect sub small w apex ex
  obtain ⟨D₀⟩ := Disk.rotation w
  let M : Drum (Disk.planeGraph G K D f) K f n (n-1) :=
    (c.project keep small).rebase (fun _ _ => Disk.edge)
  obtain ⟨U,fit⟩ := M.channel D₀ c.size (show d+1 ≤ n-1 by omega)
  refine ⟨_,_,_,_,D₀,U,compression,exclude,fit.nest (b.casing sub w) D₀,?_⟩
  intro r hr
  have u := fit.trace r hr
  refine ⟨fun _ hx => .inl (.inl (u.inside (by omega) hx)),?_⟩
  intro _ j
  have x := ((U.wheel r).line j).start
  exact ⟨c.row r,.inr ⟨_,(u _ x).1,(U.wheel r).sub _ x⟩⟩

#print axioms Drum.rebase
#print axioms Disk.protected_nest

end GNRS.Flat
