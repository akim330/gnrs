import Proofs.Combinatorics.GNRSGridInterior

/-!
# Discarding interfering paths

Thinning a disjoint family can be combined with trimming each
survivor. There are two uses. A single path must be avoided when
routing different pairs. When choosing endpoints, all the other
selected paths must be avoided at the same time.
-/

namespace GNRS.Grid
open SimpleGraph Finset
open scoped Classical
variable {V I : Type*} {G : SimpleGraph V} {W S T : Set V} {b k r : ℕ}

/-- The support formulation of an unrestricted linkage. -/
lemma Linkage.bundle (link : Linkage G S T b) : Bundle G Set.univ S T b := by
  obtain ⟨a,c,p,ends,apart⟩ := link
  refine ⟨fun i => {z | z ∈ (p i).support},?_,?_⟩
  · exact fun i => ⟨Set.subset_univ _,a i,(ends i).1,c i,(ends i).2.1,p i,(ends i).2.2,rfl⟩
  · exact fun i j ne => Set.disjoint_left.mpr (fun z => apart i j ne z)

/-- Keep any prescribed number of good paths, shrinking their
supports as needed for the required passage. The exceptional
indices form the finite set `E`. -/
lemma bundle_outside (P : Fin b → Set V) (apart : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (E : Finset (Fin b)) (room : k + E.card ≤ b)
    (good : ∀ i ∉ E, ∃ U ⊆ P i, Passage G W S T U) :
    Bundle G W S T k := by
  have le : Fintype.card (Fin k) ≤ Fintype.card ↥(univ \ E) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    apply le_trans _ (le_card_sdiff E univ)
    rw [card_univ,Fintype.card_fin]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le le
  choose U sub pass using fun i => good (f i) (mem_sdiff.mp (f i).property).2
  refine ⟨U,pass,fun i j ne => Disjoint.mono (sub i) (sub j) (apart _ _ ?_)⟩
  exact fun eq => ne (f.injective (Subtype.ext eq))

/-- Restriction to a smaller number of paths. -/
lemma Bundle.thin (link : Bundle G W S T b) (le : k ≤ b) : Bundle G W S T k := by
  obtain ⟨P,paths,apart⟩ := link
  exact bundle_outside P apart ∅ (by simpa) (fun i _ => ⟨P i,Set.Subset.rfl,paths i⟩)

/-- At most `r` supports meet `U`, so a family of size `k + r` can
supply `k` passages outside `U`. -/
lemma miss_one (P : Fin (k + r) → Set V) (paths : ∀ i, Passage G W S T (P i))
    (apart : ∀ i j, i ≠ j → Disjoint (P i) (P j)) (U : Set V)
    (small : (univ.filter fun i => (P i ∩ U).Nonempty).card ≤ r) :
    Bundle G (W \ U) S T k := by
  apply bundle_outside P apart _ (Nat.add_le_add_left small k)
  intro i hi
  refine ⟨P i,Set.Subset.rfl,fun z hz => ⟨(paths i).1 hz,?_⟩,(paths i).2⟩
  exact fun hu => hi (mem_filter.mpr ⟨mem_univ _,z,hz,hu⟩)

/-- In allowing `r` losses per selected path, count only paths other
than the two endpoints. After deleting all these conflicts, trim
the two ends of each survivor to reach the exterior. -/
lemma exterior [Fintype I] (Q : I → Set V) (dis : ∀ i j, i ≠ j → Disjoint (Q i) (Q j))
    {i j : I} (ne : i ≠ j) (far : ¬ Touch G (Q i) (Q j))
    (P : Fin (k + Fintype.card I * r) → Set V)
    (paths : ∀ l, Passage G Set.univ (Q i) (Q j) (P l))
    (apart : ∀ l m, l ≠ m → Disjoint (P l) (P m))
    (small : ∀ t, i ≠ t → j ≠ t → (univ.filter fun l => (P l ∩ Q t).Nonempty).card ≤ r) :
    Bundle G (Outside Q) (Near G (Q i)) (Near G (Q j)) k := by
  let s := univ.filter fun t => i ≠ t ∧ j ≠ t
  let hits (t : I) := univ.filter fun l => (P l ∩ Q t).Nonempty
  have le : (s.biUnion hits).card ≤ Fintype.card I * r := by
    apply le_trans (card_biUnion_le_card_mul s hits r ?_) (Nat.mul_le_mul_right _ (card_le_univ s))
    intro t ht
    obtain ⟨_,it,jt⟩ := mem_filter.mp ht
    exact small t it jt
  apply bundle_outside P apart _ (Nat.add_le_add_left le k)
  intro l hl
  refine (paths l).interior dis ne (fun t ti tj => Set.disjoint_left.mpr ?_) far
  intro z hz hq
  exact hl (mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,ti.symm,tj.symm⟩,
    mem_filter.mpr ⟨mem_univ _,z,hz,hq⟩⟩)

#print axioms Linkage.bundle
#print axioms bundle_outside
#print axioms Bundle.thin
#print axioms miss_one
#print axioms exterior
end GNRS.Grid
