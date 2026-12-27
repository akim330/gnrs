import Proofs.Combinatorics.GNRSDiscCuts

/-!
# Oriented polygonal faces of an open disk

The boundary listing is oriented so that its directed edges are on
the interiors of the faces. Interior edges have two opposite darts.
Incidences are recorded before a pole or another patch is attached.
The displayed Euler equation counts darts, so it is additive when
two disks are joined along a simple path in opposite directions.
-/

noncomputable section
namespace GNRS.Disc
open SimpleGraph Relation

variable {V : Type*}

/-- One directed edge of a polygon in F. -/
def Uses (F : Set (List V)) (x y : V) : Prop := ∃ f ∈ F, Next f x y

/-- The directed edges used by the faces. -/
def darts (F : Set (List V)) : Set (V × V) := {p | Uses F p.1 p.2}

/-- The angle y-x-z inside one of the faces. -/
def Corner (F : Set (List V)) (x y z : V) : Prop :=
  ∃ f ∈ F, Next f y x ∧ Next f x z

/-- Connectivity of the link at x is tested on actual neighbors. -/
def Joins (F : Set (List V)) (x y z : V) : Prop := EqvGen (Corner F x) y z

/-- Incidence conditions common to disks and closed surfaces. -/
structure Faces (F : Set (List V)) : Prop where
  finite : F.Finite
  simple : ∀ f ∈ F, f.Nodup
  size : ∀ f ∈ F, 3 ≤ f.length
  unique : ∀ ⦃x y f g⦄, f ∈ F → g ∈ F → Next f x y → Next g x y → f = g
  vertex : ∀ ⦃x y z⦄, (Uses F x y ∨ Uses F y x) → (Uses F x z ∨ Uses F z x) →
    Joins F x y z

/-- Interior darts expected from the graph restricted to S with
the rim edges completed. -/
def Arrow (G : SimpleGraph V) (S : Set V) (L : List V) (x y : V) : Prop :=
  x ∈ S ∧ y ∈ S ∧ (G.Adj x y ∨ Next L x y) ∧ ¬ Next L y x

/-- A disk with all interior faces explicitly listed. The induced
graph on S may include perimeter edges already. -/
structure Patch (G : SimpleGraph V) (S : Set V) (L : List V) (F : Set (List V))
    : Prop extends Faces F where
  nd : L.Nodup
  long : 3 ≤ L.length
  inside : nodes L ⊆ S
  access : Access G S (nodes L)
  uses : ∀ x y, Uses F x y ↔ Arrow G S L x y
  euler : 2 * S.ncard + 2 * F.ncard = (darts F).ncard + L.length + 2

#print axioms Uses
#print axioms darts
#print axioms Corner
#print axioms Joins
#print axioms Faces
#print axioms Arrow
#print axioms Patch
end GNRS.Disc
