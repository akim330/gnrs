import Proofs.Combinatorics.GNRSDepthAllEars

/-!
# A central piece from cylindrical renditions

The input consists of a surface with ordered openings, one
rendition per opening, and small residual flaps attached along
cliques of the original surface. No cap, flag map or bounded
transaction estimate is needed as separate input. An outside
component remains confined either to one of the original cells
or to a single small residual flap.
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

/-- Data before assembling any ears, on the original graph. -/
structure Renditions (G : SimpleGraph V) (k : ℕ) (Z : Set V)
    (D : Surface S (Set.range L) d) (cell : Fin q → Set V)
    (vortex : Fin q → SimpleGraph V) : Prop where
  apart : ∀ i j, i ≠ j → Disjoint (cell i) (cell j)
  meet : ∀ i, S ∩ cell i = nodes (L i)
  pieces : ∀ i, Ear.Rendition (vortex i) k (cell i) (L i)
  edges : ∀ x ∈ unionCells S cell \ Z, ∀ y ∈ unionCells S cell \ Z, G.Adj x y →
    D.Edge x y ∨ ∃ i, x ∈ cell i ∧ y ∈ cell i ∧ (vortex i).Adj x y
  holes : ∀ C, Flap G Set.univ (unionCells S cell ∪ Z) C →
    let T := Structure.rim G (unionCells S cell) C \ Z
    T ⊆ S ∧ T.ncard ≤ 3 ∧ D.original.IsClique T

namespace Renditions
variable (h : Renditions G k Z A cell vortex)
include h

theorem habitat (B : Gathered k A cell vortex) :
    Habitat G k Z B.surf B.rest (fun i => Steiner.internal (vortex i) (B.rest i)) := by
  refine ⟨B.ready.finished,B.ready.apart,B.ready.meet,
    fun i => (B.ready.done i (by simp)).2.2,?_,?_⟩
  · rw [B.cover]
    intro x hx y hy e
    rcases h.edges x hx y hy e with m|⟨i,l,r,g⟩
    · exact .inl (B.kept _ _ m)
    rcases B.edges i x l y r g with m|s
    · exact .inl m
    exact .inr ⟨i,s.1,s.2,g,s⟩
  rw [B.cover]
  intro C f
  obtain ⟨sub,size,cl⟩ := h.holes C f
  exact ⟨sub.trans B.old,size,fun _ m _ l ne => B.kept _ _ (cl m l ne)⟩

theorem center [Finite V] (apices : Z.ncard ≤ a) (poles : q ≤ max 1 p) (genus : g ≤ m) :
    ∃ (B : Set V) (F : SimpleGraph V), S ∪ Z ⊆ B ∧
      Admissible a m p (2*(k-1)+2) B F ∧
      (∀ x ∈ B, ∀ y ∈ B, G.Adj x y → F.Adj x y) ∧
      ∀ C, Flap G Set.univ B C → F.IsClique (Structure.rim G B C) ∧
        (Structure.rim G B C).ncard ≤ a + max 3 (2*(k-1)+1) ∧
        (Flap G Set.univ (unionCells S cell ∪ Z) C ∨ ∃ i, C ⊆ cell i \ S) := by
  obtain ⟨D⟩ := A.gather h.apart h.meet h.pieces
  obtain ⟨B,F,keep,good,edges,joins⟩ := (h.habitat D).center apices poles genus
  refine ⟨B,F,(Set.union_subset_union D.old Set.Subset.rfl).trans keep,good,edges,?_⟩
  intro C f
  obtain ⟨cl,size,loc⟩ := joins C f
  refine ⟨cl,size,?_⟩
  rcases loc with m|⟨i,u⟩
  · exact .inl (by rwa [D.cover] at m)
  exact .inr ⟨i,fun _ h => ⟨D.sub i (u h).1,fun v => (u h).2 (D.old v)⟩⟩

#print axioms Renditions
#print axioms habitat
#print axioms center

end Renditions
end Surface
end GNRS.Depth
