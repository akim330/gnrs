import Proofs.Combinatorics.GNRSDepthJoin

/-!
# Subdividing an edge in all its incident polygons

When two layers are glued, they can have a common chord away from
the seam. Subdivide the old copy of this internal chord and retain
the new copy as a genuine edge. This avoids identifying the two
sides of distinct occurrences of the edge. At an old endpoint,
the operation replaces its former neighbor by a fresh vertex.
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


namespace Ends

theorem flip (h : Ends x y u v) : Ends y x u v := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩
  exact .inl ⟨rfl,rfl⟩

theorem symm (h : Ends x y u v) : Ends x y v u := Or.symm h

theorem first (h : Ends x y u v) : u = x ∨ u = y := by
  rcases h with h|h
  · exact .inl h.1.symm
  exact .inr h.2.symm

theorem unique (h : Ends x y u v) (k : Ends x y u t) : v = t := by
  unfold Ends at *
  grind

end Ends

/-- Replace both directions of one side, whenever present. -/
def Split (R : V → V → Prop) (x y z u v : V) : Prop :=
  (R u v ∧ ¬Ends x y u v) ∨ (R x y ∧ (Ends x z u v ∨ Ends y z u v))

/-- Apply the same subdivision to every incident polygon. -/
def splitEdge (P : J → V → V → Prop) (x y z : V) (i : J) := Split (P i) x y z

namespace Split
variable {R : V → V → Prop}

/-- The new neighbor corresponding to the old directed side. -/
def redirect (x y z u v : V) := if Ends x y u v then z else v

theorem redirect_inj (vne : v ≠ z) (tne : t ≠ z)
    (eq : redirect x y z u v = redirect x y z u t) : v = t := by
  unfold redirect at eq
  split at eq <;> split at eq
  · rename_i hv ht
    exact hv.unique ht
  · exact (tne eq.symm).elim
  · exact (vne eq).elim
  exact eq

theorem symm (rev : ∀ ⦃u v⦄, R u v → R v u)
    (h : Split R x y z u v) : Split R x y z v u := by
  rcases h with ⟨e,off⟩ | ⟨e,h⟩
  · exact .inl ⟨rev e,fun m => off m.symm⟩
  exact .inr ⟨e,h.imp Ends.symm Ends.symm⟩

theorem both (uz : u ≠ z) (vz : v ≠ z) :
    Split R x y z u v ↔ R u v ∧ ¬Ends x y u v := by
  refine ⟨fun h => h.resolve_right ?_,Or.inl⟩
  rintro ⟨_,e|e⟩ <;> rcases e with ⟨_,e⟩ | ⟨_,e⟩
  all_goals first | exact uz e.symm | exact vz e.symm

theorem middle (off : ∀ t, ¬ R z t) :
    Split R x y z z v ↔ R x y ∧ (v = x ∨ v = y) := by
  constructor
  · rintro (⟨h,_⟩ | ⟨h,e|e⟩)
    · exact (off _ h).elim
    · refine ⟨h,.inl ?_⟩
      rcases e with ⟨a,b⟩ | ⟨a,_⟩
      · exact b.symm.trans a.symm
      exact a.symm
    · refine ⟨h,.inr ?_⟩
      rcases e with ⟨a,b⟩ | ⟨a,_⟩
      · exact b.symm.trans a.symm
      exact a.symm
  rintro ⟨h,rfl|rfl⟩
  · exact .inr ⟨h,.inl (.inr ⟨rfl,rfl⟩)⟩
  exact .inr ⟨h,.inr (.inr ⟨rfl,rfl⟩)⟩

theorem sides : Side (splitEdge P x y z) u v ↔ Split (Side P) x y z u v := by
  constructor
  · rintro ⟨i,⟨e,m⟩ | ⟨e,m⟩⟩
    · exact .inl ⟨⟨i,e⟩,m⟩
    exact .inr ⟨⟨i,e⟩,m⟩
  rintro (⟨⟨i,e⟩,m⟩ | ⟨⟨i,e⟩,m⟩)
  · exact ⟨i,.inl ⟨e,m⟩⟩
  exact ⟨i,.inr ⟨e,m⟩⟩

#print axioms Ends.flip
#print axioms Ends.symm
#print axioms Ends.first
#print axioms Ends.unique
#print axioms Split
#print axioms splitEdge
#print axioms redirect
#print axioms redirect_inj
#print axioms symm
#print axioms both
#print axioms middle
#print axioms sides

end Split
end GNRS.Depth
