import Proofs.Combinatorics.GNRSDepthWhole

/-!
# Ordered ports with their original positions

Although the actual drawing can use a larger ambient type, each
port still has a unique original index. The definition of positions
avoids casting back and forth along lengths of mapped lists.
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

variable {R : Set (List V)} {g q p : ℕ} {L : Fin q → List V} {η : V → W}

namespace Perimeters

def ports (η : V → W) (L : Fin q → List V) : Set W :=
  {w | ∃ i, w ∈ (L i).map η}

def owner (t : ports η L) : Fin q := t.property.choose

theorem member (t : ports η L) : t.val ∈ (L (owner t)).map η := t.property.choose_spec

def site (η : V → W) (L : Fin q → List V) (i : Fin q) (j : Fin (L i).length) : ports η L :=
  ⟨η ((L i).get j),i,List.mem_map.mpr ⟨_,List.get_mem _ _,rfl⟩⟩

variable (H : Perimeters L) (inj : Function.Injective η)
include H inj

theorem belongs (t : ports η L) (i : Fin q) :
    owner t = i ↔ t.val ∈ (L i).map η :=
  ⟨fun e => e ▸ member t,fun m => (H.map inj).unique (member t) m⟩

theorem named (i : Fin q) (j : Fin (L i).length) : owner (site η L i j) = i :=
  (H.belongs inj _ _).mpr (List.mem_map.mpr ⟨_,List.get_mem _ _,rfl⟩)

theorem exact (t : ports η L) : ∃! j, site η L (owner t) j = t := by
  obtain ⟨x,hx,e⟩ := List.mem_map.mp (member t)
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hx
  refine ⟨j,Subtype.ext e,?_⟩
  intro i h
  have m : η ((L (owner t)).get i) = t.val := congrArg Subtype.val h
  exact List.nodup_iff_injective_get.mp (H.nd _) (inj (m.trans e.symm))

theorem spoke (a : W) (i : Fin q) :
    (∃ m : a ∈ ports η L, owner ⟨a,m⟩ = i) ↔ a ∈ (L i).map η :=
  ⟨fun ⟨m,h⟩ => (H.belongs inj ⟨a,m⟩ i).mp h,
   fun h => ⟨⟨i,h⟩,(H.belongs inj _ _).mpr h⟩⟩

#print axioms ports
#print axioms owner
#print axioms member
#print axioms site
#print axioms belongs
#print axioms named
#print axioms exact
#print axioms spoke

end Perimeters
end GNRS.Depth
