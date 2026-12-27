import Proofs.Combinatorics.GNRSGridInterfaces

/-!
# Arrays with an edge-minimal linkage

Theorem 9 of Diestel, Gorbunov, Jensen and Thomassen, *Highly
connected sets and the excluded grid theorem*, uses critical edges to
order repeated contacts. A column that is not selected may still
share edges with the linkage, so we keep the full family of columns.
-/

namespace GNRS.Grid
open SimpleGraph
open scoped Sym2

universe u
variable {V : Type u}

/-- Deleting an edge not internal to a column destroys the linkage of
the given size. The witness is an actual small separator. -/
def Critical {h : ℕ} (G : SimpleGraph V) (S T : Set V) (Q : Fin h → Set V) (t : ℕ) : Prop :=
  ∀ x y, G.Adj x y → (∀ j, x ∈ Q j → y ∉ Q j) →
    ∃ A B, Separation (G.deleteEdges {s(x,y)}) A B ∧ S ⊆ A ∧ T ⊆ B ∧ (A ∩ B).ncard < t

/-- At least `r` horizontal paths of a critical linkage meet at least
`d*t` common columns. The full linkage has size `t`. -/
def TightArray (G : SimpleGraph V) (r d : ℕ) : Prop :=
  ∃ (S T : Set V) (t h : ℕ) (a b : Fin t → V) (p : ∀ i, G.Walk (a i) (b i))
      (Q : Fin h → Set V) (I : Finset (Fin t)) (J : Finset (Fin h)),
    (∀ i, a i ∈ S ∧ b i ∈ T ∧ (p i).IsPath) ∧
    (∀ i j, i ≠ j → ∀ z, z ∈ (p i).support → z ∉ (p j).support) ∧
    (∀ j, PathSet G (Q j)) ∧
    (∀ i j, i ≠ j → Disjoint (Q i) (Q j)) ∧
    Critical G S T Q t ∧ r ≤ I.card ∧ d*t ≤ J.card ∧
    ∀ i ∈ I, ∀ j ∈ J, ∃ z ∈ (p i).support, z ∈ Q j

/-- The array may be found after deleting edges. A grid in this
spanning subgraph remains a grid in the host. -/
def TightSelection : Prop :=
  ∀ n r d : ℕ, 0 < n → 0 < r → 0 < d → ∃ a b : ℕ,
    ∀ {V : Type u} [Fintype V] {G : SimpleGraph V},
      LinkedPaths G a b → (∃ H ≤ G, TightArray H r d) ∨ Nonempty (Model G n)

/-- The routing step is only needed for the critical arrays. -/
def TightRouting : Prop :=
  ∀ n : ℕ, 0 < n → ∃ r d : ℕ, 0 < r ∧ 0 < d ∧
    ∀ {V : Type u} [Fintype V] {G : SimpleGraph V}, TightArray G r d → Nonempty (Model G n)

#print axioms Critical
#print axioms TightArray
#print axioms TightSelection
#print axioms TightRouting
end GNRS.Grid
