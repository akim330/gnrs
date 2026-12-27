import Proofs.Combinatorics.GNRSDepthLayer

/-!
# A fresh fan as a disk mesh

Its only exposed edges follow the listed perimeter. The pole
is adjacent to each listed vertex, with each successive pair
joined by one triangle at the pole.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

open Relation Disc
variable {J K W : Type u} {P : J → V → V → Prop} {Q : K → V → V → Prop}
  {S T : Set V} {d e n : ℕ} {x y z t u v : V} {i j k : J}

variable {p : V} {L : List V}

namespace Fan

/-- The star on the ambient type, restricted later to the disk. -/
def spokes (p : V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (x = p ∨ y = p)
  symm := ⟨fun _ _ e => ⟨Ne.symm e.1,e.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem reverse_step : Next L.reverse x y ↔ Next L y x :=
  ⟨fun e => by simpa using e.reverse,Next.reverse⟩

theorem angle (h : Next L x y) : Angle (polygons (fan p L)) p x y :=
  ⟨⟨_,mem h⟩,.inr (last _ _ _),.inl (first _ _ _)⟩

variable (nd : L.Nodup) (long : 3 ≤ L.length) (off : p ∉ L)
include long

theorem sides : Side (polygons (fan p L)) x y ↔
    Border L x y ∨ x = p ∧ y ∈ L ∨ x ∈ L ∧ y = p :=
  Polygons.incidence.trans (inc long)

include nd off

theorem directed :
    Uses (fan p L) x y ↔ Arrow (spokes p) (insert p (nodes L)) L.reverse x y := by
  rw [uses long,Arrow,reverse_step,reverse_step]
  constructor
  · rintro (e|⟨rfl,h⟩|⟨h,rfl⟩)
    · exact ⟨.inr e.right,.inr e.left,.inr e,e.asymm nd long⟩
    · exact ⟨.inl rfl,.inr h,.inl ⟨fun e => off (e ▸ h),.inl rfl⟩,fun e => off e.left⟩
    exact ⟨.inr h,.inl rfl,.inl ⟨fun e => off (e ▸ h),.inr rfl⟩,fun e => off e.right⟩
  rintro ⟨hx,hy,e|e,_⟩
  · rcases e with ⟨ne,rfl|rfl⟩
    · exact .inr (.inl ⟨rfl,hy.resolve_left ne.symm⟩)
    exact .inr (.inr ⟨hx.resolve_left ne,rfl⟩)
  exact .inl e

variable [Finite V]

theorem patch : Disc.Patch (spokes p) (insert p (nodes L)) L.reverse (fan p L) := by
  have eq : nodes L.reverse = nodes L := by ext; simp
  refine ⟨faces nd long off,List.nodup_reverse.mpr nd,by simpa using long,?_,?_,
    fun _ _ => directed nd long off,?_⟩
  · rw [eq]
    exact Set.subset_insert _ _
  · rw [eq]
    rintro v (rfl|m)
    · obtain ⟨x,h⟩ := List.exists_mem_of_ne_nil L (by intro e; simp [e] at long)
      exact ⟨x,h,(Via.refl (spokes v) (Set.mem_insert v (nodes L))).step (.inr h) ⟨fun e => off (e ▸ h),.inl rfl⟩⟩
    exact ⟨v,m,Via.refl _ (.inr m)⟩
  rw [Set.ncard_insert_of_notMem (show p ∉ nodes L from off),nodes_ncard nd,
    count nd long,dart_count nd long off,List.length_reverse]
  omega

theorem mesh : Mesh (insert p (nodes L)) (polygons (fan p L)) 1 :=
  Polygons.mesh (patch nd long off)

theorem border : Exposed (polygons (fan p L)) x y ↔ Border L x y := by
  rw [Polygons.border (patch nd long off),Border,Border,reverse_step,reverse_step]
  exact or_comm

#print axioms spokes
#print axioms reverse_step
#print axioms angle
#print axioms sides
#print axioms directed
#print axioms patch
#print axioms mesh
#print axioms border

end Fan
end GNRS.Depth
