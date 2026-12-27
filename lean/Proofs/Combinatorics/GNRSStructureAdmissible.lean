import Proofs.Combinatorics.GNRSStructureLinked
import Proofs.Combinatorics.GNRSStructure

/-!
# Preserving the cellular hypothesis when enlarging a center

A graph whose components occur in cores retains this property
on arbitrary subgraphs. Consequently adjoining a bounded number of
vertices and completing all edges incident to them only increases
the allowed number of exceptional vertices. This permits adding the
incoming clique after finding the actual cellular portion.
-/

noncomputable section
namespace GNRS
open SimpleGraph

universe u
variable {V U : Type u} {G H : SimpleGraph V} {F : SimpleGraph U}
  {g p w a b : ℕ} {B X : Set V}

namespace Vortex

/-- New components may be proper parts of old ones. Use the map
on components induced by the subgraph embedding. -/
lemma Completed.subgraph (h : Completed g p w G)
    (f : U → V) (inj : Function.Injective f)
    (edge : ∀ x y, F.Adj x y → G.Adj (f x) (f y)) : Completed g p w F := by
  intro D
  let j : F →g G := ⟨f,fun {x y} => edge x y⟩
  have mem (x : D.supp) : f x ∈ (D.map j).supp :=
    congrArg (ConnectedComponent.map j) x.property
  obtain ⟨W,fin,K,core,i,one,carry⟩ := h (D.map j)
  refine ⟨W,fin,K,core,fun x => i ⟨f x,mem x⟩,?_,?_⟩
  · exact fun _ _ e => Subtype.ext (inj (congrArg Subtype.val (one e)))
  exact fun x y e => carry ⟨f x,mem x⟩ ⟨f y,mem y⟩ (edge _ _ e)

end Vortex
namespace Structure

/-- The exact residual condition on an ambient bag. Vertices of Z
outside the bag have no effect and may be discarded. -/
def Admissible (a g p w : ℕ) (B : Set V) (H : SimpleGraph V) : Prop :=
  ∃ Z : Set V, Z.ncard ≤ a ∧ Vortex.Completed g p w (H.induce (B \ Z))

lemma trivial_bag (h : B.ncard ≤ a) : Admissible a g p w B H := by
  refine ⟨B,h,?_⟩
  intro D
  obtain ⟨x⟩ := D.connected_toSimpleGraph.nonempty
  exact (x.val.property.2 x.val.property.1).elim

/-- Put back all edges to the new exceptional vertices. This both
covers the real graph and completes every enlarged adhesion. -/
def fill (H : SimpleGraph V) (X : Set V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (H.Adj x y ∨ x ∈ X ∨ y ∈ X)
  symm.symm _ _ h := ⟨h.1.symm,h.2.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)⟩
  loopless.irrefl _ h := h.1 rfl

lemma fill_clique {A : Set V} (h : H.IsClique B) (sub : A ⊆ B ∪ X) : (fill H X).IsClique A := by
  intro x hx y hy ne
  refine ⟨ne,?_⟩
  rcases sub hx with m | m
  · rcases sub hy with n | n
    · exact Or.inl (h m n ne)
    exact Or.inr (Or.inr n)
  exact Or.inr (Or.inl m)

/-- Surviving old edges form a subgraph of the old residual graph. -/
lemma Admissible.add (h : Admissible a g p w B H) (size : a + X.ncard ≤ b) :
    Admissible b g p w (B ∪ X) (fill H X) := by
  obtain ⟨Z,z,ok⟩ := h
  refine ⟨Z ∪ X,(Set.ncard_union_le _ _).trans ((Nat.add_le_add_right z _).trans size),?_⟩
  have off (x : ↥((B ∪ X) \ (Z ∪ X))) : x.val ∉ X := fun m => x.property.2 (Or.inr m)
  let f : ↥((B ∪ X) \ (Z ∪ X)) → ↥(B \ Z) := fun x =>
    ⟨x,x.property.1.resolve_right (off x),fun m => x.property.2 (Or.inl m)⟩
  refine ok.subgraph f (fun _ _ e => Subtype.ext (congrArg (fun u : ↥(B \ Z) => u.val) e)) ?_
  intro x y e
  exact e.2.resolve_right (not_or.mpr ⟨off x,off y⟩)

/-- Convert the ambient form into the subtype form in
`Problem.StructureAt`. No exception outside the bag is counted. -/
lemma Admissible.piece [Finite V] (h : Admissible a g p w B H) :
    ∃ Y : Set B, Y.ncard ≤ a ∧ Vortex.Completed g p w ((H.induce B).induce Yᶜ) := by
  obtain ⟨Z,z,ok⟩ := h
  let Y : Set B := Subtype.val ⁻¹' Z
  refine ⟨Y,?_,?_⟩
  · rw [← Set.ncard_image_of_injective Y Subtype.val_injective]
    exact (Set.ncard_le_ncard (Set.image_preimage_subset _ _)).trans z
  let f : ↥(Yᶜ) → ↥(B \ Z) := fun x => ⟨x.val,x.val.property,x.property⟩
  exact ok.subgraph f (fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun u : ↥(B \ Z) => u.val) e)))
    (fun _ _ e => e)

#print axioms Vortex.Completed.subgraph
#print axioms Admissible
#print axioms trivial_bag
#print axioms fill
#print axioms fill_clique
#print axioms Admissible.add
#print axioms Admissible.piece

end Structure
end GNRS
