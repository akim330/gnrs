import Proofs.Combinatorics.GNRSBagMinor

/-!
# Coloring connected sets through bags

For a connected set the bags meeting it form a subtree. This follows
from the crossing lemmas in `GNRSBagMinor`. Removing a set whose first
bag is last in the parent-before-child order, all its neighbors among
the remaining sets meet this first bag. Hence a bounded number of
colors suffices even if the decomposition has arbitrarily many bags.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open SimpleGraph Assembly Finset

variable {V : Type*} {G : SimpleGraph V} {n k m : ℕ}
  {T : Decomposition G n} {S : Finset (Set V)}

/-- A uniform bound on the number of connected sets meeting a bag,
deduced from multiplicity at each true vertex. -/
theorem bag_count [Fintype V] (small : ∀ i, (T.bag i).ncard ≤ k)
    (many : ∀ x, (S.filter (fun C => x ∈ C)).card ≤ m) (i : Fin (n + 1)) :
    (S.filter (fun C => T.Hits C i)).card ≤ k * m := by
  let Q := fun x => S.filter (fun C => x ∈ C)
  have sub : S.filter (fun C => T.Hits C i) ⊆ (T.bag i).toFinset.biUnion Q := by
    intro C hC
    obtain ⟨mem, z, hz, hi⟩ := mem_filter.mp hC
    exact mem_biUnion.mpr ⟨z, Set.mem_toFinset.mpr hi, mem_filter.mpr ⟨mem, hz⟩⟩
  apply (card_le_card sub).trans
  apply (card_biUnion_le_card_mul _ Q m (fun x _ => many x)).trans
  have size : (T.bag i).toFinset.card ≤ k := by
    rw [← Set.ncard_eq_toFinset_card']
    exact small i
  exact Nat.mul_le_mul_right m size

/-- The topmost common meeting point for two intersecting subtrees
is the later of their first occurrences. -/
theorem earlier_neighbor {C D : Set V} {i j z : Fin (n + 1)}
    (hc : (G.induce C).Connected) (hd : (G.induce D).Connected)
    (c : T.Hits C i) (d : T.Hits D j)
    (first : ∀ t, T.Hits C t → i ≤ t) (le : j ≤ i)
    (cz : T.Hits C z) (dz : T.Hits D z) : T.Hits D i := by
  rcases le.lt_or_eq with lt | rfl
  · exact (T.hits_both hd dz d (T.below_first hc c first cz) (fun h => lt.not_ge h.le)).1
  · exact d

/-- Assign a natural color at most `k*m`, keeping one spare color so
there are no exceptions at zero. -/
theorem color_sets [Fintype V] (small : ∀ i, (T.bag i).ncard ≤ k)
    (conn : ∀ C ∈ S, (G.induce C).Connected)
    (many : ∀ x, (S.filter (fun C => x ∈ C)).card ≤ m) :
    ∃ χ : Set V → ℕ, (∀ C ∈ S, χ C ≤ k * m) ∧
      ∀ C ∈ S, ∀ D ∈ S, ∀ i, T.Hits C i → T.Hits D i → χ C = χ D → C = D := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ne : S.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp ne]
      exact ⟨fun _ => 0, by simp, by simp⟩
    have choose (C : Set V) : ∃ i, C ∈ S → T.Hits C i ∧ ∀ t, T.Hits C t → i ≤ t := by
      by_cases h : C ∈ S
      · obtain ⟨i, hi⟩ := T.first_hit (conn C h)
        exact ⟨i, fun _ => hi⟩
      · exact ⟨0, fun e => (h e).elim⟩
    choose top ht using choose
    obtain ⟨C, hc, hi⟩ := S.exists_max_image top ne
    have many' (x) : ((S.erase C).filter (fun D => x ∈ D)).card ≤ m :=
      (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (many x)
    obtain ⟨χ, bound, good⟩ := ih (S.erase C) (erase_ssubset hc)
      (fun D h => conn D (mem_of_mem_erase h)) many'
    let N := S.filter (fun D => T.Hits D (top C))
    have size : (N.image χ).card < (range (k * m + 1)).card := by
      rw [card_range]
      exact Nat.lt_succ_of_le (card_image_le.trans (bag_count small many _))
    obtain ⟨u, hu, unused⟩ := exists_mem_notMem_of_card_lt_card size
    let χ' := fun D => if D = C then u else χ D
    have fresh (D) (hd : D ∈ S) (i) (ci : T.Hits C i) (di : T.Hits D i)
        (eq : χ' C = χ' D) : C = D := by
      by_contra h
      have d := earlier_neighbor (conn _ hc) (conn _ hd) (ht C hc).1 (ht D hd).1
        (ht C hc).2 (hi D hd) ci di
      apply unused
      exact mem_image.mpr ⟨D, mem_filter.mpr ⟨hd, d⟩, by simpa [χ', Ne.symm h] using eq.symm⟩
    refine ⟨χ', ?_, ?_⟩
    · intro D hd
      by_cases e : D = C
      · simpa [χ', e] using Nat.le_of_lt_succ (mem_range.mp hu)
      · simpa [χ', e] using bound D (mem_erase.mpr ⟨e, hd⟩)
    intro D hd E he i di ei eq
    by_cases d : D = C
    · subst D
      exact fresh _ he _ di ei eq
    by_cases e : E = C
    · subst E
      exact (fresh _ hd _ ei di eq.symm).symm
    exact good _ (mem_erase.mpr ⟨d, hd⟩) _ (mem_erase.mpr ⟨e, he⟩) i di ei
      (by simpa [χ', d, e] using eq)

#print axioms bag_count
#print axioms earlier_neighbor
#print axioms color_sets

end GNRS.Width
