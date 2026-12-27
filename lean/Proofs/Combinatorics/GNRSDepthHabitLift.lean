import Proofs.Combinatorics.GNRSDepthHabitat

/-!
# Lifting the incidences to the drawing

The isolated extra labels have no graph adjacencies. In particular
a flap without an original vertex has empty rim. All other flaps
come directly from the original graph.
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

namespace Surface.Habitat
variable (H : Habitat G k Z A cell vortex)

include H

theorem apart (i j : Fin q) (ne : i ≠ j) :
    Disjoint (A.cells cell i) (A.cells cell j) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
  exact Set.disjoint_left.mp (H.disjoint i j ne) hx (A.incl.injective e ▸ hy)

theorem port (i : Fin q) (j : Fin (L i).length) :
    A.incl ((L i).get j) ∈ A.cells cell i :=
  ⟨_,((H.overlap i).superset (List.get_mem _ _)).2,rfl⟩

theorem contact (i : Fin q) (a : A.W) (h : a ∈ A.cells cell i) (b : a ∈ A.base) :
    ∃ j, A.incl ((L i).get j) = a := by
  obtain ⟨x,m,rfl⟩ := h
  have mem : x ∈ L i := (H.overlap i).subset ⟨(A.exact x).mp b,m⟩
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp mem
  exact ⟨j,rfl⟩

theorem lifted_edges :
    ∀ x ∈ unionCells A.base (A.cells cell) \ A.incl '' Z,
    ∀ y ∈ unionCells A.base (A.cells cell) \ A.incl '' Z, (G.map A.incl).Adj x y →
      (x ∈ A.base ∧ y ∈ A.base ∧ A.graph.Adj x y) ∨
        ∃ i, x ∈ A.cells cell i ∧ y ∈ A.cells cell i ∧ ((vortex i).map A.incl).Adj x y := by
  intro a ha b hb e
  obtain ⟨x,y,adj,rfl,rfl⟩ := (map_adj A.incl G _ _).mp e
  have lift (x : V) (h : A.incl x ∈ unionCells A.base (A.cells cell) \ A.incl '' Z) :
      x ∈ unionCells S cell \ Z :=
    ⟨(A.pull_cells cell).subset h.1,fun z => h.2 (Set.mem_image_of_mem _ z)⟩
  rcases H.edges x (lift x ha) y (lift y hb) adj with m|⟨i,u,v,h⟩
  · exact .inl ⟨A.mesh.first m,A.mesh.last m,m⟩
  exact .inr ⟨i,⟨x,u,rfl⟩,⟨y,v,rfl⟩,map_adj_apply.mpr h⟩

theorem lifted_holes [Finite V] (D : Set A.W)
    (flap : Flap (G.map A.incl) Set.univ (unionCells A.base (A.cells cell) ∪ A.incl '' Z) D) :
    let B := Structure.rim (G.map A.incl) (unionCells A.base (A.cells cell)) D \ A.incl '' Z
    B ⊆ A.base ∧ B.ncard ≤ 3 ∧ A.graph.IsClique B := by
  dsimp only
  by_cases has : ∃ x, A.incl x ∈ D
  · obtain ⟨x,hx⟩ := has
    obtain ⟨C,f,rfl⟩ := Transport.original flap hx
    rw [A.pull_all] at f
    have info := H.holes C f
    dsimp only at info
    rw [Transport.adhesion,A.pull_cells,← Set.image_sdiff A.incl.injective,
      Set.ncard_image_of_injective _ A.incl.injective]
    refine ⟨?_,info.2.1,?_⟩
    · rintro _ ⟨u,h,rfl⟩
      exact (A.exact u).mpr (info.1 h)
    rintro _ ⟨u,m,rfl⟩ _ ⟨v,n,rfl⟩ ne
    exact info.2.2 m n (fun e => ne (congrArg _ e))
  have empty : Structure.rim (G.map A.incl) (unionCells A.base (A.cells cell)) D = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro x ⟨_,y,hy,e⟩
    obtain ⟨u,v,_,_,rfl⟩ := (map_adj A.incl G x y).mp e
    exact has ⟨v,hy⟩
  rw [empty,Set.empty_sdiff]
  exact ⟨Set.empty_subset _,by simp,fun _ m => m.elim⟩

#print axioms apart
#print axioms port
#print axioms contact
#print axioms lifted_edges
#print axioms lifted_holes

end Surface.Habitat
end GNRS.Depth
