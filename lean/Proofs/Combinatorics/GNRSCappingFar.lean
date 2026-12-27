import Proofs.Combinatorics.GNRSCappingSurface

/-!
# The surface under the new ring

Glue only the long strip to the surface that ends at row b. The one new
rim is the far circuit of the new ring.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Column Depth Depth.Surface Depth.Surface.System Round Flat Flat.Channel
open Flat.Channel.Fan Steiner Bend Strip Function

universe u

section Order
variable {V : Type u} {q m : ℕ} {S : Set V} {L M : Fin q → List V}

/-- Rims may be listed from another start or in the other direction. -/
theorem same_perimeters (o : Perimeters L) (e : ∀ k, Same (L k) (M k)) : Perimeters M where
  nd k := (e k).simple (o.nd k)
  long k := (o.long k).trans_eq (e k).size
  unique i j x p r := o.unique ((e i).vertices.symm.subset p) ((e j).vertices.symm.subset r)

theorem same_surface (B : Surface S (Set.range L) m) (e : ∀ k, Same (L k) (M k)) :
    ∃ C : Surface S (Set.range M) m, ∀ x y, C.Edge x y ↔ B.Edge x y := by
  refine ⟨B.reorder fun x y => ?_,fun _ _ => Iff.rfl⟩
  constructor
  · rintro ⟨_,⟨k,rfl⟩,h⟩
    exact ⟨_,⟨k,rfl⟩,(e k).side h⟩
  rintro ⟨_,⟨k,rfl⟩,h⟩
  exact ⟨_,⟨k,rfl⟩,(e k).symm.side h⟩

theorem revise_same {f : Fin q → List V} {i : Fin q} {P Q : List V} (e : Same P Q)
    (k) : Same (revise {i} f (fun _ : Fin 1 => P) k) (revise {i} f (fun _ : Fin 1 => Q) k) := by
  obtain ⟨j | j,rfl⟩ := (index {i} 1).surjective k
  · rw [System.old,System.old]
    exact .inl (List.IsRotated.refl _)
  rwa [System.add,System.add]

end Order

variable {V : Type u} [Fintype V] {E : SimpleGraph V} {M : List V} {T Z W K : Set V}
  {n d c b k room m z δ : ℕ} {a : Active E T Z M n d} {D : Column.Rotation a.P}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel b).rim}

namespace Crown
variable {x : Extract a h W K false k room} {s : Fan.Selection x.w x.l m z (x.l+k+1) δ}
  {F : x.Cut m z} (y : Crown x g s F)

/-- The long strip lies in the cell. -/
theorem strip_sub (core : h.core ⊆ K) : y.stripSet ⊆ K := by
  rintro v ((p|p)|p)
  · exact core (face_core _ y.sectors.split p)
  · exact (x.rung.sub (F.middle_sub p)).1
  exact core (face_core _ y.sectors.roll.roll.split p)

/-- Beyond row b only its two ends are found. -/
theorem strip_core (u : a.Cuts D) (o : Oriented a.U c h) (v : Oriented a.U b g) (hc : 1 ≤ c)
    (cb : c < b) (bd : b ≤ d) : g.core ∩ y.stripSet =
    nodes (Depth.segment (a.U.stop (b-1) (x.row.x (s.slot (m+1)))) y.X₁
      (a.U.stop (b-1) (x.row.x (s.slot (z-1))))) ∪
    nodes (Depth.segment (a.U.stop (b-1) (x.row.y (s.slot (m+1)))) y.X₃
      (a.U.stop (b-1) (x.row.y (s.slot (z-1))))) := by
  have p := y.top.bottom_meet y.sectors.split
  have q := y.low.bottom_meet y.sectors.roll.roll.split
  rw [g.sheet_core] at p q
  have off : Disjoint g.core F.B := by
    rw [Set.disjoint_left]
    intro w hw hb
    have r := v.strict u.nest o hc cb bd hw
    exact r.2 (face_strip (F' := h.core) (x := x) Set.Subset.rfl ⟨r.1,F.middle_sub hb⟩)
  rw [← p,← q,stripSet,Set.inter_union_distrib_left,Set.inter_union_distrib_left,
    off.inter_eq,Set.union_empty,Set.inter_comm,Set.inter_comm g.core]

theorem far_surface {S : Set V} {q e : ℕ} {f : Fin q → List V} {i : Fin q}
    (B : Surface (S ∪ g.core) (Set.range (update f i (a.U.wheel b).rim)) e)
    (per : Perimeters (update f i (a.U.wheel b).rim))
    (u : a.Cuts D) (o : Oriented a.U c h) (v : Oriented a.U b g) (hc : 1 ≤ c)
    (cb : c < b) (bd : b ≤ d) (old : S ∩ y.stripSet ⊆ g.core)
    (off : ∀ p r, Rim (others f i) p r → p ∉ y.stripSet) :
    Perimeters (revise {i} f (fun _ : Fin 1 => y.far)) ∧
    ∃ C : Surface (S ∪ g.core ∪ y.stripSet)
        (Set.range (revise {i} f (fun _ : Fin 1 => y.far))) (e+1),
      ∀ p r, C.Edge p r ↔ B.Edge p r ∨ y.stripGraph.Adj p r := by
  have other : others (update f i (a.U.wheel b).rim) i = others f i := by
    unfold others
    exact Set.image_congr fun j hj => update_of_ne hj _ _
  have meet : (S ∪ g.core) ∩ y.stripSet = g.core ∩ y.stripSet := by
    rw [Set.union_inter_distrib_right]
    exact Set.union_eq_self_of_subset_left fun w m => ⟨old m,m.2⟩
  have got := half_indexed B per (by rw [update_self]; exact .inl y.order_inner)
    (meet.trans (y.strip_core u o v hc cb bd)) (by rwa [other]) y.strip
  rw [revise_update] at got
  obtain ⟨per',C,ed⟩ := got
  have same := revise_same (f := f) (i := i) y.far_bare.symm
  obtain ⟨C',ed'⟩ := same_surface C same
  exact ⟨same_perimeters per' same,C',fun p r => (ed' p r).trans (ed p r)⟩

end Crown

#print axioms Crown.strip_core
#print axioms Crown.far_surface
end GNRS.Tiles
