import Proofs.Combinatorics.GNRSFlagParity
import Proofs.Combinatorics.GNRSFlagLabel

/-!
# Switching the matching on four flags

For one edge the two choices of matching are the two dimensions
of a square. If two old components are involved, the parity lemma
forces the two new pairs to lie in the same component. Thus the
operation merges exactly two components. In general the component
count changes by at most one.
-/

noncomputable section
open scoped Classical
namespace GNRS.Vortex.FlagMap

variable {W I : Type*} {G : SimpleGraph W} (D : FlagMap G I)
  {R S : Set (Sym2 W)} {i j : I}

/-- Only the selected edge changes, in either direction. -/
structure Switch (R S : Set (Sym2 W)) (i : I) : Prop where
  flip : D.edge i ∈ R ↔ D.edge i ∉ S
  rest : ∀ e, e ≠ D.edge i → (e ∈ R ↔ e ∈ S)

lemma insert_switch (out : D.edge i ∉ R) : D.Switch R (insert (D.edge i) R) i := by
  exact ⟨by simp [out], fun e ne => by simp [ne]⟩

lemma remove_switch (hin : D.edge i ∈ R) : D.Switch R (R \ {D.edge i}) i := by
  exact ⟨by simp [hin], fun e ne => by simp [ne]⟩

namespace Switch
variable {D} (s : D.Switch R S i)
include s

lemma symm : D.Switch S R i := by
  refine ⟨?_, fun _ h => (s.rest _ h).symm⟩
  have h := s.flip
  tauto

lemma fixed (h : D.edge j ≠ D.edge i) : D.mate R j = D.mate S j := by
  simp only [mate,s.rest _ h]

/-- The two matching steps on the four flags commute. -/
lemma commute : D.mate S (D.mate R i) = D.mate R (D.mate S i) := by
  by_cases h : D.edge i ∈ R
  · have k := s.flip.mp h
    rw [D.mate_in h,D.mate_out k,D.mate_out (by rwa [D.edge_a]),
      D.mate_in (by rwa [D.edge_b]),D.ab]
  · have k := s.symm.flip.mpr h
    rw [D.mate_out h,D.mate_in k,D.mate_in (by rwa [D.edge_b]),
      D.mate_out (by rwa [D.edge_a]),D.ab]

/-- The two possible matchings give both pairs of opposite sides
of the square. -/
lemma four (h : D.edge j = D.edge i) :
    j = i ∨ j = D.mate R i ∨ j = D.mate S i ∨ j = D.mate R (D.mate S i) := by
  have fs := D.same_edge h.symm
  by_cases m : D.edge i ∈ R
  · have k := s.flip.mp m
    rw [D.mate_in m,D.mate_out k,D.mate_in (by rwa [D.edge_b]),D.ab]
    tauto
  · have k := s.symm.flip.mpr m
    rw [D.mate_out m,D.mate_in k,D.mate_out (by rwa [D.edge_a])]
    exact fs

/-- On every new pair, the old component names agree or are
the two distinguished names in either order. -/
lemma names (j : I) :
    D.place R (D.mate S j) = D.place R j ∨
      (D.place R (D.mate S j) = D.place R i ∧ D.place R j = D.place R (D.mate S i)) ∨
      (D.place R (D.mate S j) = D.place R (D.mate S i) ∧ D.place R j = D.place R i) := by
  by_cases h : D.edge j = D.edge i
  · rcases s.four h with rfl | rfl | rfl | rfl
    · exact .inr (.inr ⟨rfl,rfl⟩)
    · exact .inr (.inr ⟨by rw [s.commute,D.place_mate],D.place_mate _ _⟩)
    · exact .inr (.inl ⟨by rw [D.mate_mate],rfl⟩)
    · exact .inr (.inl ⟨by rw [← s.commute,D.mate_mate,D.place_mate],D.place_mate _ _⟩)
  · exact .inl (by rw [← s.fixed h,D.place_mate])

variable [Finite I]

lemma lower : Nat.card (D.boundary R) ≤ Nat.card (D.boundary S) + 1 :=
  D.read_one (D.place_onto R) _ _ s.names (D.place_c R)

lemma upper : Nat.card (D.boundary S) ≤ Nat.card (D.boundary R) + 1 :=
  s.symm.lower

/-- The old mate of the chosen flag is the only possible second
exit. In particular its new component still contains the flag. -/
lemma retain (h : D.place R (D.mate S i) ≠ D.place R i) :
    D.place S (D.mate R i) = D.place S i := by
  obtain ⟨j,ne,hs,hr,exit⟩ := D.second_exit (D.place_c R) i h
  have edge : D.edge j = D.edge i := by
    by_contra bad
    exact exit (by rw [← s.fixed bad,D.place_mate,hr])
  rcases s.four edge with e | e | e | e
  · exact (ne e).elim
  · exact e ▸ hs
  · exact (h (e ▸ hr)).elim
  · rw [e,D.place_mate] at hr
    exact (h hr).elim

/-- When distinct components are joined, even the old matching
steps preserve the new class. -/
lemma preserves (h : D.place R (D.mate S i) ≠ D.place R i) (j : I) :
    D.place S (D.mate R j) = D.place S j := by
  rcases s.symm.names j with he | ⟨a,b⟩ | ⟨a,b⟩
  · exact he
  · exact a.trans ((s.retain h).symm.trans b.symm)
  · exact a.trans ((s.retain h).trans b.symm)

/-- The component count drops by exactly one. -/
theorem merge (h : D.place R (D.mate S i) ≠ D.place R i) :
    Nat.card (D.boundary R) = Nat.card (D.boundary S) + 1 := by
  have lt : Nat.card (D.boundary S) < Nat.card (D.boundary R) := by
    by_contra! bad
    exact h ((D.read_exact (D.place_onto S) (s.preserves h) (D.place_c S) bad).mpr
      (D.place_mate S i))
  exact s.lower.antisymm lt

end Switch

#print axioms insert_switch
#print axioms remove_switch
#print axioms Switch.symm
#print axioms Switch.fixed
#print axioms Switch.commute
#print axioms Switch.four
#print axioms Switch.names
#print axioms Switch.lower
#print axioms Switch.upper
#print axioms Switch.retain
#print axioms Switch.preserves
#print axioms Switch.merge

end GNRS.Vortex.FlagMap
