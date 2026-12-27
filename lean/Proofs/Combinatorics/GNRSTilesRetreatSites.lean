import Proofs.Combinatorics.GNRSTilesRetreat

/-!
# Checking cell and rim intersections after returning the annuli

An old cell meeting a selected annulus does so on its own near
rim. For another selected cell, that rim is inside its separate
annulus. For a passive cell it is already a rim of the bare surface.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner

universe u
variable {V : Type u} {G P E : SimpleGraph V} {L M N : List V}
  {S T Z K R C : Set V} {n d i j t : ℕ} {U : Channel P n d}
open Function
variable {q m : ℕ} {k l : Fin q} {f : Fin q → List V}
  {cell : Fin q → Set V} {net : Fin q → SimpleGraph V}
  {A : Surface S (Set.range f) m}
variable {g : Fin q → List V} {B : Surface T (Set.range g) m}
  {I : Set (Fin q)} {Y : Fin q → Set V} {H : Fin q → SimpleGraph V}

namespace Retreat

variable (r : Retreat A B I Y H) (sys : Surface.System G Z B cell net)
include r

theorem rim_bare (k : Fin q) : nodes (f k) ⊆ S :=
  Depth.Strip.listed A (Set.mem_range_self _) ((by decide : 2 ≤ 3).trans (r.orders.long k))

include sys

theorem common (h : k ∈ I) : cell k ∩ Y k = nodes (g k) :=
  Set.Subset.antisymm
    (fun _ u => (sys.meet k).subset ⟨r.layer h u.2,u.1⟩)
    (fun _ u => ⟨sys.inside k u,(r.ring k h).inside u⟩)

theorem separate (h : l ∈ I) (ne : k ≠ l) : Disjoint (cell k) (Y l) := by
  refine Set.disjoint_left.mpr ?_
  intro x u v
  have m := (sys.meet k).subset ⟨r.layer h v,u⟩
  by_cases t : k ∈ I
  · exact Set.disjoint_left.mp (r.apart k t l h ne) ((r.ring k t).inside m) v
  rw [r.same k t] at m
  exact ne (r.orders.unique m ((r.meet l h).subset ⟨r.rim_bare k m,v⟩))

theorem disjoint (k l : Fin q) (ne : k ≠ l) :
    Disjoint (cells I Y cell k) (cells I Y cell l) := by
  unfold cells
  split_ifs with u v v
  · rw [Set.disjoint_union_left,Set.disjoint_union_right,Set.disjoint_union_right]
    exact ⟨⟨sys.apart k l ne,r.separate sys v ne⟩,
      (r.separate sys u (Ne.symm ne)).symm,r.apart k u l v ne⟩
  · exact Set.disjoint_union_left.mpr ⟨sys.apart k l ne,(r.separate sys u (Ne.symm ne)).symm⟩
  · exact Set.disjoint_union_right.mpr ⟨sys.apart k l ne,r.separate sys v ne⟩
  exact sys.apart k l ne

theorem footprint (k : Fin q) : S ∩ cells I Y cell k = nodes (f k) := by
  by_cases h : k ∈ I
  · rw [cells,ite_eq_left h,Set.inter_union_distrib_left,← r.meet k h]
    exact Set.union_eq_self_of_subset_left fun _ u =>
      ⟨u.1,(r.ring k h).inside ((sys.meet k).subset ⟨r.base u.1,u.2⟩)⟩
  rw [cells,ite_eq_right h]
  have eq := sys.meet k
  rw [r.same k h] at eq
  exact Set.Subset.antisymm
    (fun _ u => eq.subset ⟨r.base u.1,u.2⟩)
    (fun _ u => ⟨r.rim_bare k u,(eq.superset u).2⟩)

#print axioms rim_bare
#print axioms common
#print axioms separate
#print axioms disjoint
#print axioms footprint

end Retreat
end GNRS.Tiles
