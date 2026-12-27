import Proofs.Combinatorics.GNRSDepthEarCenter

/-!
# Open societies on a surface

One cell lies along each prescribed perimeter. No restriction on
transactions or on the graph within a cell is imposed. A cell
graph can omit edges covered by the base and can also contain
extra edges from a previous compression.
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

/-- Incidence data for the intermediate stages of the surgery. -/
structure System (G : SimpleGraph V) (Z : Set V)
    (D : Surface S (Set.range L) d) (cell : Fin q → Set V)
    (vortex : Fin q → SimpleGraph V) : Prop where
  apart : ∀ i j, i ≠ j → Disjoint (cell i) (cell j)
  meet : ∀ i, S ∩ cell i = nodes (L i)
  orders : Perimeters L
  edges : ∀ x ∈ unionCells S cell \ Z, ∀ y ∈ unionCells S cell \ Z, G.Adj x y →
    D.Edge x y ∨ ∃ i, x ∈ cell i ∧ y ∈ cell i ∧ (vortex i).Adj x y
  holes : ∀ C, Flap G Set.univ (unionCells S cell ∪ Z) C →
    let T := Structure.rim G (unionCells S cell) C \ Z
    T ⊆ S ∧ T.ncard ≤ 3 ∧ D.original.IsClique T

theorem System.renditions (h : System G Z D cell vortex)
    (parts : ∀ i, Ear.Rendition (vortex i) k (cell i) (L i)) :
    Renditions G k Z D cell vortex :=
  ⟨h.apart,h.meet,parts,h.edges,h.holes⟩

theorem System.inside (h : System G Z D cell vortex) (i : Fin q) :
    nodes (L i) ⊆ cell i :=
  fun _ m => ((h.meet i).superset m).2

theorem System.base (h : System G Z D cell vortex) (i : Fin q) :
    nodes (L i) ⊆ S :=
  fun _ m => ((h.meet i).superset m).1

#print axioms System
#print axioms System.renditions
#print axioms System.inside
#print axioms System.base

end Surface
end GNRS.Depth
