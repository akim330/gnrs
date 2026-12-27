import Proofs.Combinatorics.GNRSDepthLiftFlap

/-!
# A labeled surface with cells in the original graph

All contacts, transactions and components refer to the original
vertices. The drawing itself may contain extra vertices used to
resolve repeated chords. Small components need at most three
non-apex neighbors, already forming a clique on the surface.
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

/-- Only ordinary labeled adjacencies, before completing bags. -/
def original (D : Surface S R d) := D.graph.comap D.label

/-- The label, recorded as an embedding of the vertex types. -/
def incl (D : Surface S R d) : V ↪ D.W := ⟨D.label,D.injective⟩

theorem preimage (D : Surface S R d) : D.incl ⁻¹' D.base = S := by
  ext x
  exact D.exact x

/-- Place a cell at each of the listed openings. A cell may have
its own graph, for example after completing smaller body regions. -/
structure Habitat (G : SimpleGraph V) (k : ℕ) (Z : Set V)
    (A : Surface S (Set.range L) (g+q)) (cell : Fin q → Set V)
    (vortex : Fin q → SimpleGraph V) : Prop where
  orders : Perimeters L
  disjoint : ∀ i j, i ≠ j → Disjoint (cell i) (cell j)
  overlap : ∀ i, S ∩ cell i = nodes (L i)
  depth : ∀ i, Bounded (vortex i) (L i).get k
  edges : ∀ x ∈ unionCells S cell \ Z, ∀ y ∈ unionCells S cell \ Z, G.Adj x y →
    A.Edge x y ∨ ∃ i, x ∈ cell i ∧ y ∈ cell i ∧ (vortex i).Adj x y
  holes : ∀ C, Flap G Set.univ (unionCells S cell ∪ Z) C →
    let B := Structure.rim G (unionCells S cell) C \ Z
    B ⊆ S ∧ B.ncard ≤ 3 ∧ A.original.IsClique B

def cells (D : Surface S R d) (U : Fin q → Set V) (i : Fin q) := D.incl '' U i

theorem pull_cells (D : Surface S R d) (U : Fin q → Set V) :
    D.incl ⁻¹' unionCells D.base (D.cells U) = unionCells S U := by
  ext x
  change D.incl x ∈ D.base ∨ (∃ i, D.incl x ∈ D.incl '' U i) ↔ x ∈ S ∨ ∃ i, x ∈ U i
  refine or_congr (D.exact _) (exists_congr fun i => ?_)
  exact ⟨fun ⟨_,h,e⟩ => D.incl.injective e ▸ h,Set.mem_image_of_mem D.incl⟩

theorem pull_all (D : Surface S R d) (U : Fin q → Set V) (Z : Set V) :
    D.incl ⁻¹' (unionCells D.base (D.cells U) ∪ D.incl '' Z) = unionCells S U ∪ Z := by
  rw [Set.preimage_union,D.pull_cells,Set.preimage_image_eq _ D.incl.injective]

#print axioms original
#print axioms incl
#print axioms preimage
#print axioms Habitat
#print axioms cells
#print axioms pull_cells
#print axioms pull_all

end Surface
end GNRS.Depth
