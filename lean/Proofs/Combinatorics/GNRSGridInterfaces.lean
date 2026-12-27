import Proofs.Combinatorics.GNRSGridTarget

/-!
# Interfaces for the qualitative grid minor theorem

The paths in one linkage must be mutually vertex-disjoint. Linkages
for different pairs may intersect, even inside a third path. An array
imposes no order on the contacts and permits repeated intersections.
All bounds precede the finite graph and there is no connectedness
assumption on the whole graph.
-/

namespace GNRS.Grid
open SimpleGraph

universe u
variable {V : Type u}

/-- A nonempty vertex set ordered by a simple path, possibly a point. -/
def PathSet (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ x y, ∃ p : G.Walk x y, p.IsPath ∧ S = {z | z ∈ p.support}

/-- Vertex-disjoint paths, including endpoints. A vertex in both sets
can be used as a path of length zero. -/
def Linkage (G : SimpleGraph V) (S T : Set V) (k : ℕ) : Prop :=
  ∃ a b : Fin k → V, ∃ p : ∀ i, G.Walk (a i) (b i),
    (∀ i, a i ∈ S ∧ b i ∈ T ∧ (p i).IsPath) ∧
      ∀ i j, i ≠ j → ∀ z, z ∈ (p i).support → z ∉ (p j).support

/-- Vertex Menger in the form required for two portions of a path. -/
def Menger : Prop :=
  ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {S T : Set V} {k : ℕ},
    (∀ A B, Separation G A B → S ⊆ A → T ⊆ B → k ≤ (A ∩ B).ncard) →
    Linkage G S T k

/-- Each pair of disjoint paths admits a large linkage. There is no
simultaneous disjointness condition between different linkages. -/
def LinkedPaths (G : SimpleGraph V) (r k : ℕ) : Prop :=
  ∃ P : Fin r → Set V, (∀ i, PathSet G (P i)) ∧
    (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
    ∀ i j, i ≠ j → Linkage G (P i) (P j) k

/-- Split a path meeting a bramble of high order. -/
def Extraction : Prop :=
  ∀ r k : ℕ, ∃ N : ℕ, ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {X : Set V},
    WellLinked G X → N ≤ X.ncard → LinkedPaths G r k

/-- Two disjoint families meeting across the families. The intersections
can be disconnected and need not occur in the same order. -/
def ArrayPaths (G : SimpleGraph V) (r k : ℕ) : Prop :=
  ∃ (P : Fin r → Set V) (Q : Fin k → Set V),
    (∀ i, PathSet G (P i)) ∧ (∀ j, PathSet G (Q j)) ∧
    (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
    (∀ i j, i ≠ j → Disjoint (Q i) (Q j)) ∧ ∀ i j, (P i ∩ Q j).Nonempty

/-- Either the linkages yield an array, or they can be used to
construct a grid directly. -/
def Selection : Prop :=
  ∀ n r k : ℕ, 0 < n → ∃ a b : ℕ, ∀ {V : Type u} [Fintype V] {G : SimpleGraph V},
    LinkedPaths G a b → ArrayPaths G r k ∨ Nonempty (Model G n)

/-- Recover actual disjoint grid branches from an array of paths. -/
def Routing : Prop :=
  ∀ n : ℕ, 0 < n → ∃ r k : ℕ, ∀ {V : Type u} [Fintype V] {G : SimpleGraph V},
    ArrayPaths G r k → Nonempty (Model G n)

/-- The qualitative grid theorem, before control of its position. -/
def Uncontrolled : Prop :=
  ∀ n : ℕ, 0 < n → ∃ N : ℕ, ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {X : Set V},
    WellLinked G X → N ≤ X.ncard → Nonempty (Model G n)

#print axioms PathSet
#print axioms Linkage
#print axioms Menger
#print axioms LinkedPaths
#print axioms Extraction
#print axioms ArrayPaths
#print axioms Selection
#print axioms Routing
#print axioms Uncontrolled

end GNRS.Grid
