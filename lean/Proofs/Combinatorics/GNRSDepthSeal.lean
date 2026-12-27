import Proofs.Combinatorics.GNRSDepthFanCount

/-!
# Gluing a fan to an oriented boundary

Only local conditions are needed. Each boundary edge appears
in its forward direction alone, and the pole has no incident
edge in the old drawing. No assumption on the other boundaries
or the genus of the existing drawing enters here.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

variable {J A B : Type*} {G : SimpleGraph V}
open Relation

open Disc
variable {L : List A} {x y z : A}


variable {p : A} {F : Set (List A)}

/-- Boundary component ready to be closed at a new pole. -/
structure Opening (F : Set (List A)) (L : List A) (p : A) : Prop where
  nd : L.Nodup
  long : 3 ≤ L.length
  fresh : ∀ x, ¬ Inc F p x
  border : ∀ ⦃x y⦄, Next L x y → Uses F x y ∧ ¬ Uses F y x

namespace Opening
variable (D : Opening F L p)
include D

theorem off : p ∉ L := by
  intro hp
  obtain ⟨x,e⟩ := Next.out ((show 2 ≤ 3 by decide).trans D.long) hp
  exact D.fresh x (.inl (D.border e).1)

theorem separate : Disjoint (darts F) (darts (fan p L)) := by
  rw [Set.disjoint_left]
  rintro ⟨x,y⟩ h k
  rcases (Fan.uses D.long).mp k with e | ⟨rfl,_⟩ | ⟨_,rfl⟩
  · exact (D.border e).2 h
  · exact D.fresh _ (.inl h)
  · exact D.fresh _ (.inr h)

theorem share : Share F (fan p L) := by
  intro x y z xy xz
  have ne : x ≠ p := fun e => D.fresh _ (e ▸ xy)
  have hx := Fan.contact D.long xz ne
  obtain ⟨t,e⟩ := Next.out ((show 2 ≤ 3 by decide).trans D.long) hx
  exact ⟨t,.inl (D.border e).1,.inr ((Fan.uses D.long).mpr (.inl e))⟩

variable [Finite A] (H : Faces F)

theorem faces (h : Faces F) : Faces (F ∪ fan p L) :=
  h.union (Fan.faces D.nd D.long D.off) D.separate D.share

theorem count (h : Faces F) : (F ∪ fan p L).ncard = F.ncard + L.length := by
  rw [Set.ncard_union_eq (h.separate D.separate) h.finite
    (Fan.faces D.nd D.long D.off).finite,Fan.count D.nd D.long]

theorem dart_count : (darts (F ∪ fan p L)).ncard = (darts F).ncard + 3 * L.length := by
  rw [darts_union,Set.ncard_union_eq D.separate,Fan.dart_count D.nd D.long D.off]

#print axioms Opening
#print axioms off
#print axioms separate
#print axioms share
#print axioms faces
#print axioms count
#print axioms dart_count

end Opening
end GNRS.Depth
