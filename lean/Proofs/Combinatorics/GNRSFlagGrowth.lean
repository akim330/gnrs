import Proofs.Combinatorics.GNRSFlagCotree

/-!
# Boundary inequalities for subsets of edges

Every time one includes an edge the number of boundary components
can go up or down by at most one. For an edge between two different
components the count always drops. The first fact is summed here.
-/

noncomputable section
open scoped Classical
namespace GNRS.Vortex.FlagMap

variable {W I : Type*} [Finite I] [Finite W] {G : SimpleGraph W} (D : FlagMap G I)
  {R S : Set (Sym2 W)}

/-- Toggle the edges of S that have not yet been included.
This works independently of any connectivity hypothesis. -/
lemma change_count (R : Set (Sym2 W)) (sub : S ⊆ G.edgeSet) :
    Nat.card (D.boundary (R ∪ S)) ≤ Nat.card (D.boundary R) + S.ncard ∧
    Nat.card (D.boundary R) ≤ Nat.card (D.boundary (R ∪ S)) + S.ncard := by
  induction S, Set.toFinite S using Set.Finite.induction_on with
  | empty => simp
  | @insert e S out _ ih =>
    obtain ⟨a,b⟩ := ih (fun _ h => sub (Set.mem_insert_of_mem _ h))
    obtain ⟨i,rfl⟩ := D.flags_of_mem (sub (Set.mem_insert e S))
    rw [Set.ncard_insert_of_notMem out,Set.union_insert]
    by_cases h : D.edge i ∈ R ∪ S
    · rw [Set.insert_eq_of_mem h]
      omega
    have c := (D.insert_switch h).lower
    have d := (D.insert_switch h).upper
    omega

/-- Symmetric comparison in a form convenient for Euler counts. -/
lemma compare (sub : R ⊆ S) (inside : S ⊆ G.edgeSet) :
    Nat.card (D.boundary S) + R.ncard ≤ Nat.card (D.boundary R) + S.ncard ∧
    Nat.card (D.boundary R) + R.ncard ≤ Nat.card (D.boundary S) + S.ncard := by
  have h := D.change_count R (Set.sdiff_subset (t := R) |>.trans inside)
  rw [Set.union_sdiff_cancel sub] at h
  have k := Set.ncard_sdiff_add_ncard_of_subset sub
  omega

lemma complete_bound (sub : R ⊆ G.edgeSet) :
    Nat.card (D.faces ∅) + R.ncard ≤ Nat.card (D.boundary R) + G.edgeSet.ncard := by
  rw [← D.boundary_full]
  exact (D.compare sub (Set.Subset.refl _)).1

#print axioms change_count
#print axioms compare
#print axioms complete_bound

end GNRS.Vortex.FlagMap
