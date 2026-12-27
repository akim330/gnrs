import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Prod
import Proofs.Combinatorics.GNRSProblem

/-!
# Controlled grid minors for the unweighted GNRS structure problem

The small side of a low-order separation contains few prescribed
vertices. We need an entire row and column of a grid minor on the
opposite open side. An uncontrolled grid behind a tiny separator
would supply no information about the part requiring decomposition.
The well-linked condition is stated using cardinalities so that
vertices on the separator are handled in both sides' inequalities.
-/

noncomputable section
namespace GNRS.Grid
open SimpleGraph

universe u
variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

/-- A vertex separation, allowing either open side to be empty. -/
structure Separation (G : SimpleGraph V) (A B : Set V) : Prop where
  cover : A ∪ B = Set.univ
  apart : ∀ x ∈ A \ B, ∀ y ∈ B \ A, ¬ G.Adj x y

/-- When the set is large enough to split into two parts both
strictly larger than the separator, such parts cannot be assigned
to opposite sides. Vertices of the intersection may go either way. -/
def WellLinked (G : SimpleGraph V) (X : Set V) : Prop :=
  ∀ A B, Separation G A B → 2 * (A ∩ B).ncard + 2 ≤ X.ncard →
    (X ∩ A).ncard ≤ (A ∩ B).ncard ∨ (X ∩ B).ncard ≤ (A ∩ B).ncard

/-- An ordinary grid with each axis having `n` vertices. -/
def square (n : ℕ) := (pathGraph n).boxProd (pathGraph n)

/-- Keep the branch sets of a grid minor so they can be tested
against *all* small separators after the model is chosen. -/
structure Model (G : SimpleGraph V) (n : ℕ) where
  branch : Fin n × Fin n → Set V
  connected : ∀ z, (G.induce (branch z)).Connected
  disjoint : ∀ z t, z ≠ t → Disjoint (branch z) (branch t)
  edge : ∀ z t, (square n).Adj z t → ∃ x ∈ branch z, ∃ y ∈ branch t, G.Adj x y

theorem Model.minor (M : Model G n) : Problem.Minor (square n) G :=
  ⟨M.branch, M.connected, M.disjoint, M.edge⟩

/-- A complete cross on the large side. The witness may depend
on the separation. No branch of this cross may touch the separator. -/
def Model.Tracks (M : Model G n) (X : Set V) (r : ℕ) : Prop :=
  ∀ A B, Separation G A B → (A ∩ B).ncard < r → (X ∩ A).ncard ≤ (A ∩ B).ncard →
    ∃ i j : Fin n, (∀ t, M.branch (i,t) ⊆ B \ A) ∧ (∀ t, M.branch (t,j) ⊆ B \ A)

/-- Target for the controlled grid theorem. No growth rate in
`r` is needed. In particular a Ramsey bound suffices. -/
def Controlled : Prop :=
  ∀ r : ℕ, 0 < r → ∃ k : ℕ,
    ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {X : Set V},
      WellLinked G X → k ≤ X.ncard →
      ∃ n ≥ r, ∃ M : Model G n, M.Tracks X r

#print axioms Separation
#print axioms WellLinked
#print axioms square
#print axioms Model
#print axioms Model.minor
#print axioms Model.Tracks
#print axioms Controlled

end GNRS.Grid
