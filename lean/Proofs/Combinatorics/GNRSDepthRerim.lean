import Proofs.Combinatorics.GNRSDepthHabitCenter
import Proofs.Combinatorics.GNRSDepthEars

/-!
# Choosing one active hole in a family of renditions

A change of notation for the boundary leaves the drawing and
its edges definitionally unchanged. Thus one index can be
singled out, processed, and returned to the family.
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

open Structure
variable {G : SimpleGraph V} {a k m : ℕ} {Z C : Set V}
  {A : Surface S (Set.range L) (g+q)} {cell : Fin q → Set V}
  {vortex : Fin q → SimpleGraph V}

namespace Surface
open Function
variable {D : Surface S (Set.range L) d} {U : Set (Fin q)} {i j : Fin q}

/-- Change only the displayed set of perimeter names. -/
def reindex {R' : Set (List V)} (B : Surface S R d) (eq : R = R') : Surface S R' d where
  W := B.W
  finite := B.finite
  I := B.I
  label := B.label
  injective := B.injective
  base := B.base
  sides := B.sides
  mesh := B.mesh
  exact := B.exact
  border := by rw [← eq]; exact B.border

def others (L : Fin q → List V) (i : Fin q) := L '' {j | j ≠ i}

theorem others_eq (L : Fin q → List V) (i : Fin q) :
    Set.range L = insert (L i) (others L i) := by
  ext B
  constructor
  · rintro ⟨j,rfl⟩
    by_cases m : j = i
    · exact .inl (congrArg L m)
    exact .inr ⟨j,m,rfl⟩
  rintro (rfl|⟨j,_,rfl⟩)
  · exact ⟨i,rfl⟩
  exact ⟨j,rfl⟩

theorem replace_eq (L : Fin q → List V) (i : Fin q) (B : List V) :
    insert B (others L i) = Set.range (update L i B) := by
  rw [others_eq (update L i B) i,update_self]
  have eq : others L i = others (update L i B) i := by
    ext K
    constructor
    · rintro ⟨j,h,rfl⟩
      exact ⟨j,h,update_of_ne h _ _⟩
    rintro ⟨j,h,rfl⟩
    exact ⟨j,h,(update_of_ne h _ _).symm⟩
  rw [eq]

/-- Exactly those indices in U still await assembly. -/
structure Pending (k : ℕ) (D : Surface S (Set.range L) d)
    (cell : Fin q → Set V) (vortex : Fin q → SimpleGraph V) (U : Set (Fin q)) : Prop where
  apart : ∀ i j, i ≠ j → Disjoint (cell i) (cell j)
  meet : ∀ i, S ∩ cell i = nodes (L i)
  fresh : ∀ i ∈ U, Ear.Rendition (vortex i) k (cell i) (L i)
  done : ∀ i ∉ U, (L i).Nodup ∧ 3 ≤ (L i).length ∧
    Bounded (Steiner.internal (vortex i) (cell i)) (L i).get k

def focus (B : Surface S (Set.range L) d) (i : Fin q) :=
  B.reindex (others_eq L i)

theorem Pending.process [Finite V] (P : Pending k D cell vortex U) (m : i ∈ U) :
    Nonempty (Ear.Assembled (vortex i) k (cell i) (D.focus i)) := by
  apply (P.fresh i m).assemble _ (P.meet i)
  rintro x y ⟨_,⟨j,h,rfl⟩,e⟩
  exact Set.disjoint_left.mp (P.apart j i h) (((P.meet j).superset e.left).2)

#print axioms reindex
#print axioms others
#print axioms others_eq
#print axioms replace_eq
#print axioms Pending
#print axioms focus
#print axioms Pending.process

end Surface
end GNRS.Depth
