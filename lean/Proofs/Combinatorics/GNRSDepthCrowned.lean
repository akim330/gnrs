import Proofs.Combinatorics.GNRSDepthPortLists

/-!
# Capping a labeled surface

Introduce one new pole per ordered perimeter. The ordinary graph
of this capped surface has all ordinary sides of the drawing,
including any extra edges and subdivision vertices.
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

namespace Surface
variable (A : Surface S (Set.range L) (g+q)) (H : Perimeters L)

/-- The ordinary graph on the larger vertex type of the mesh. -/
def graph (D : Surface S R d) : SimpleGraph D.W where
  Adj := Side D.sides
  symm := ⟨fun _ _ h => D.mesh.reverse h⟩
  loopless := ⟨fun _ h => D.mesh.ne h rfl⟩

/-- Auxiliary graph with the prescribed spokes, whose vertices
include exactly the active labels and the new poles. -/
def crown := auxiliary A.graph A.base (Perimeters.ports A.label L) Perimeters.owner

/-- Use the full ambient type of the drawing for the cap construction. -/
def mark : A.base ⊕ Fin q → A.W ⊕ Fin q
  | .inl x => .inl x.val
  | .inr i => .inr i

theorem mark_inj : Function.Injective A.mark := by
  rintro (x|i) (y|j) e
  · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj e))
  · cases e
  · cases e
  exact congrArg Sum.inr (Sum.inr.inj e)

theorem mark_range : Set.range A.mark =
    (Sum.inl '' A.base) ∪ Set.range (Sum.inr : Fin q → A.W ⊕ Fin q) := by
  ext a
  constructor
  · rintro ⟨x|i,rfl⟩
    · exact .inl ⟨x,x.property,rfl⟩
    exact .inr ⟨i,rfl⟩
  rintro (⟨x,h,rfl⟩|⟨i,rfl⟩)
  · exact ⟨.inl ⟨x,h⟩,rfl⟩
  exact ⟨.inr i,rfl⟩

theorem rim (a b : A.W) :
    Exposed A.sides a b ↔ ∃ i, Border ((L i).map A.label) a b := by
  rw [A.border]
  constructor
  · rintro ⟨x,y,rfl,rfl,_,⟨i,rfl⟩,e⟩
    exact ⟨i,e.map _⟩
  rintro ⟨i,e⟩
  obtain ⟨x,y,h,rfl,rfl⟩ := Border.mapped.mp e
  exact ⟨x,y,rfl,rfl,_,⟨i,rfl⟩,h⟩

theorem promoted (a b : A.W ⊕ Fin q) :
    Exposed (Promote Sum.inl A.sides) a b ↔
      ∃ i, Border (((L i).map A.label).map Sum.inl) a b := by
  rw [Promote.border Sum.inl_injective]
  constructor
  · rintro ⟨x,y,h,rfl,rfl⟩
    obtain ⟨i,e⟩ := (A.rim x y).mp h
    exact ⟨i,e.map _⟩
  rintro ⟨i,e⟩
  obtain ⟨x,y,h,rfl,rfl⟩ := Border.mapped.mp e
  exact ⟨x,y,(A.rim _ _).mpr ⟨i,h⟩,rfl,rfl⟩

include H

theorem ports : Perimeters.ports A.label L ⊆ A.base := by
  rintro x ⟨i,m⟩
  obtain ⟨y,e⟩ := Next.out ((show 2 ≤ 3 by decide).trans ((H.map A.injective).long i)) m
  exact A.mesh.first ((A.rim _ _).mpr ⟨i,.inl e⟩).side

theorem crown_edges (x y : A.base ⊕ Fin q) :
    Side (Promote Sum.inl A.sides) (A.mark x) (A.mark y) ∨
      (∃ i, Spoke (Sum.inr i) (((L i).map A.label).map Sum.inl) (A.mark x) (A.mark y))
        ↔ A.crown.Adj x y := by
  cases x <;> cases y
  · simp [mark,Spoke,crown,auxiliary_ordinary,graph]
    exact Promote.at_side Sum.inl_injective
  · rw [crown,auxiliary_spoke,H.spoke A.injective]
    simp [mark,Spoke,Promote.sides]
  · rw [adj_comm,crown,auxiliary_spoke,H.spoke A.injective]
    simp [mark,Spoke,Promote.sides]
  simp [mark,Spoke,Promote.sides,crown,auxiliary]

#print axioms graph
#print axioms crown
#print axioms mark
#print axioms mark_inj
#print axioms mark_range
#print axioms rim
#print axioms promoted
#print axioms ports
#print axioms crown_edges

end Surface
end GNRS.Depth
