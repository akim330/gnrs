import Proofs.Combinatorics.GNRSEarSwitch

/-!
# Rerouting away from one buffer

A transaction of order k has at most 2k marked points. Among 2k+2
pairwise disjoint connected buffers, each reaching the rim, two
contain no such point. If the transaction has been chosen in a
minimal graph, one of those two is untouched by every path.
-/

noncomputable section
namespace GNRS.Ear
open SimpleGraph Set

variable {V I : Type*} {G : SimpleGraph V} {S : Set V} {n k : ℕ} {f : Fin n → V}
  {M : Bend.Family n} {T : I → Set V}

lemma two_available [Fintype I] (h : Bend.Matching M)
    (apart : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (size : 2 * M.card + 2 ≤ Fintype.card I) :
    ∃ i j, i ≠ j ∧ Available M f (T i) ∧ Available M f (T j) := by
  classical
  have nn : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let P := M.biUnion id
  have bound : P.card ≤ 2 * M.card := calc
    _ ≤ ∑ p ∈ M, (id p).card := Finset.card_biUnion_le
    _ = ∑ _p ∈ M, 2 := Finset.sum_congr rfl (fun p hp => h.two _ hp)
    _ = _ := by simp [mul_comm]
  have exists_owner (a : Fin n) : ∃ i, ∀ j, f a ∈ T j → i = j := by
    by_cases e : ∃ j, f a ∈ T j
    · obtain ⟨i,hi⟩ := e
      exact ⟨i,fun j hj => by_contra fun ne => Set.disjoint_left.mp (apart _ _ ne) hi hj⟩
    exact ⟨Classical.choice nn,fun j hj => (e ⟨j,hj⟩).elim⟩
  choose owner own using exists_owner
  let Q := Finset.univ \ P.image owner
  have count : Q.card + (P.image owner).card = Fintype.card I :=
    (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)).trans Finset.card_univ
  have many : 1 < Q.card := by
    have b := Finset.card_image_le (s := P) (f := owner)
    omega
  have free (i) (hi : i ∈ Q) : Available M f (T i) := by
    rintro t ⟨p,hp,ht⟩ m
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr
      ⟨t,Finset.mem_biUnion.mpr ⟨p,hp,ht⟩,own t i m⟩)
  obtain ⟨i,hi,j,hj,ij⟩ := Finset.one_lt_card.mp many
  exact ⟨i,j,ij,free i hi,free j hj⟩

/-- Existence of some realization missing an entire buffer. No
condition on how each buffer meets the rest of the graph is needed. -/
theorem Crooked.avoid [Finite V] [Fintype I] (h : Crooked G S f k) (hk : 4 ≤ k)
    (inj : Function.Injective f) (size : 2 * k + 2 ≤ Fintype.card I) (b : Buffers G T)
    (apart : ∀ i j, i ≠ j → Disjoint (T i) (T j)) (sub : ∀ i, T i ⊆ S)
    (start : ∀ i, (T i ∩ Set.range f).Nonempty) :
    ∃ M U, Bend.Crooked M ∧ M.card = k ∧ Routes G S f M U ∧
      ∃ i, Disjoint (T i) (used M U) := by
  obtain ⟨H,s,c,⟨M,W,m,card,r⟩,best⟩ := h.critical b
  obtain ⟨U,u⟩ := r.exact m.toMatching
  have state : State H S f k T M U := ⟨best,c,sub,apart,m,card,u⟩
  refine ⟨M,U,m,card,u.toRoutes.graph s,?_⟩
  obtain ⟨i,j,ij,free,other⟩ := two_available (f := f) m.toMatching apart (by omega)
  by_contra bad
  have meet (i) : (T i ∩ used M U).Nonempty :=
    Set.not_disjoint_iff_nonempty_inter.mp fun e => bad ⟨i,e⟩
  obtain ⟨_,_,_,_,hit⟩ := u.hit inj (c i) free (start i) (meet i)
  obtain ⟨_,_,_,_,hit'⟩ := u.hit inj (c j) other (start j) (meet j)
  exact state.no_two hk ij hit hit'

#print axioms two_available
#print axioms Crooked.avoid
end GNRS.Ear
