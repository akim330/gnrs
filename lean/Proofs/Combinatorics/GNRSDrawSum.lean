import Proofs.Combinatorics.GNRSDrawAdd

/-!
# Conditioning in finite independent sums

The sample supports in §§9–11 of `Research/GNRSChangingLengths.md` may
be indexed by arbitrary finite types. Iterate the two-variable product,
retaining the ability to condition on all but one coordinate. The
support assertion uses a single tuple of rows for all vertices.
-/

noncomputable section
namespace GNRS.Draw
open Finset

variable {V α : Type*} {s : Finset α} {P : α → Draw V} {Q : Draw V}

/-- A sample space has at least one row, also when the vertex type
is empty. -/
lemma row (Q : Draw V) : Nonempty Q.Ω := by
  by_contra! h
  have ht := Q.total
  simp at ht

/-- Properties of a sum needed in the local and global arguments.
The variation identity is for a pair on which all but one coordinate
have zero difference. -/
structure Adds (s : Finset α) (P : α → Draw V) (Q : Draw V) : Prop where
  point : ∀ r, ∃ k : ∀ i, (P i).Ω, ∀ v, Q.f r v = ∑ i ∈ s, (P i).f (k i) v
  mean : ∀ v, Q.mean v = ∑ i ∈ s, (P i).mean v
  gain : ∀ i ∈ s, ∀ {v z d}, (P i).Gain v z d → Q.Gain v z d
  variation : ∀ i ∈ s, ∀ v z, (∀ j ∈ s, j ≠ i → ∀ r, (P j).f r v = (P j).f r z) →
    Q.variation v z = (P i).variation v z

/-- A constant difference of zero on every summand remains zero on
the whole sum, in every outcome. -/
lemma Adds.same (a : Adds s P Q) {v z : V}
    (h : ∀ i ∈ s, ∀ k, (P i).f k v = (P i).f k z) (r : Q.Ω) : Q.f r v = Q.f r z := by
  obtain ⟨k, hk⟩ := a.point r
  rw [hk, hk]
  exact sum_congr rfl fun i hi => h i hi _

/-- A pointwise gap estimate adds with no loss. -/
lemma Adds.bound (a : Adds s P Q) {v z : V} (d : α → ℝ)
    (h : ∀ i ∈ s, ∀ k, (P i).f k v - (P i).f k z ≤ d i) (r : Q.Ω) :
    Q.f r v - Q.f r z ≤ ∑ i ∈ s, d i := by
  obtain ⟨k, hk⟩ := a.point r
  rw [hk, hk, ← sum_sub_distrib]
  exact sum_le_sum fun i hi => h i hi _

/-- Independent product with a fresh summand. -/
lemma Adds.insert [DecidableEq α] (a : Adds s P Q) {i : α} (hi : i ∉ s) :
    Adds (insert i s) P ((P i).plus Q) := by
  constructor
  · intro r
    obtain ⟨k, hk⟩ := a.point r.2
    refine ⟨Function.update k i r.1, ?_⟩
    intro v
    change (P i).f r.1 v + Q.f r.2 v = _
    rw [sum_insert hi, Function.update_self, hk]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
  · intro v
    rw [plus_mean, a.mean, sum_insert hi]
  · intro j hj v z d h
    rcases mem_insert.mp hj with rfl | hjs
    · exact gain_left _ _ h
    · exact gain_right _ _ (a.gain j hjs h)
  · intro j hj v z h
    rcases mem_insert.mp hj with rfl | hjs
    · apply variation_left
      exact a.same (fun k hk => h k (mem_insert_of_mem hk) (ne_of_mem_of_not_mem hk hi))
    · rw [variation_right _ _ (h i (mem_insert_self _ _) (ne_of_mem_of_not_mem hjs hi).symm)]
      exact a.variation j hjs v z (fun k hk => h k (mem_insert_of_mem hk))

/-- Realize the full finite sum, also for the empty index set. -/
theorem independent_sum (s : Finset α) (P : α → Draw V) : ∃ Q : Draw V, Adds s P Q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fixed (fun _ => 0), ?_⟩
    constructor
    · intro r
      exact ⟨fun i => Classical.choice (P i).row, fun _ => (sum_empty).symm⟩
    · intro v
      rw [fixed_mean, sum_empty]
    · simp
    · simp
  | @insert i s hi ih =>
    obtain ⟨Q, hQ⟩ := ih
    exact ⟨_, hQ.insert hi⟩

#print axioms row
#print axioms Adds.same
#print axioms Adds.bound
#print axioms Adds.insert
#print axioms independent_sum

end GNRS.Draw
