import Proofs.Combinatorics.GNRSGridInterfaces

/-!
# Path families in a prescribed vertex set

The vertices eligible for one passage lie in `W`. Starting and ending
sets may intersect, so a one-vertex passage is permitted. The bundle
requires vertex-disjointness only within this family.
-/

namespace GNRS.Grid
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {W W' S T C : Set V}

/-- The full support of a path in `W` from `S` to `T`. -/
def Passage (G : SimpleGraph V) (W S T C : Set V) : Prop :=
  C ⊆ W ∧ ∃ a ∈ S, ∃ b ∈ T, ∃ p : G.Walk a b, p.IsPath ∧ C = {z | z ∈ p.support}

/-- Disjoint path supports for a fixed pair of terminal sets. -/
def Bundle (G : SimpleGraph V) (W S T : Set V) (k : ℕ) : Prop :=
  ∃ U : Fin k → Set V, (∀ i, Passage G W S T (U i)) ∧
    ∀ i j, i ≠ j → Disjoint (U i) (U j)

/-- Vertices not used by any set of the family. -/
def Outside {ι : Type*} (P : ι → Set V) : Set V := {x | ∀ i, x ∉ P i}

/-- Vertices adjacent to at least one vertex of the set. -/
def Near (G : SimpleGraph V) (S : Set V) : Set V := {x | ∃ a ∈ S, G.Adj a x}

/-- An edge between the two sets. -/
def Touch (G : SimpleGraph V) (S T : Set V) : Prop := ∃ a ∈ S, ∃ b ∈ T, G.Adj a b

/-- Forget the terminal sets and the ambient restriction. -/
lemma Passage.pathSet (p : Passage G W S T C) : PathSet G C := by
  obtain ⟨_,a,_,b,_,w,path,eq⟩ := p
  exact ⟨a,b,w,path,eq⟩

/-- Enlarging the available vertex set keeps every passage. -/
lemma Passage.mono (p : Passage G W S T C) (le : W ⊆ W') : Passage G W' S T C :=
  ⟨p.1.trans le,p.2⟩

#print axioms Passage
#print axioms Bundle
#print axioms Outside
#print axioms Near
#print axioms Touch
#print axioms Passage.pathSet
#print axioms Passage.mono
end GNRS.Grid
