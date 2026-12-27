module

public import Proofs.Combinatorics.GNRSAugmentArms
public import Proofs.Combinatorics.GNRSAugmentPartitionArms

/-!
# Clearing the retained base paths

Apply the initial rerouting of KTW's leap augmentation lemma to the
two families of reserves at once. Any base path meeting a rerouted
arm then contains some arm start. Such starts are also the witnesses
that identify all the extra chords that need further rerouting.
-/

@[expose] public section

namespace GNRS.Augment
open SimpleGraph Finset
open scoped Classical

variable {V C I J : Type*} {G : SimpleGraph V} {S X Y : Set V}
  {B : C → Set V} {p q : C → V} {Q : I → Set V} {a b : I → V}
  {A : J → Set V} {s : J → V}

/-- Keep both index types when minimizing over the combined family
of disjoint fixed reserves. -/
lemma Pairs.sum (P : Pairs G X B p q) (D : Pairs G X Q a b)
    (sep : ∀ c i, Disjoint (B c) (Q i)) :
    Pairs G X (Sum.elim B Q) (Sum.elim p a) (Sum.elim q b) := by
  constructor
  · rintro (c | i)
    · exact P.conn c
    · exact D.conn i
  · rintro (c | i)
    · exact P.ends c
    · exact D.ends i
  · rintro (c | i) (d | j) ne
    · exact P.disjoint (fun eq => ne (congrArg Sum.inl eq))
    · exact sep c j
    · exact (sep d i).symm
    · exact D.disjoint (fun eq => ne (congrArg Sum.inr eq))

/-- Delete the base reserves with a start, losing at most one per
arm. All remaining base reserves, and all extra reserves without a
start, are disjoint from the entire rerouted linkage. -/
theorem clear [Fintype C] [Fintype I] [Fintype J] [DecidableEq C]
    (P : Pairs G X B p q) (D : Pairs G X Q a b)
    (sep : ∀ c i, Disjoint (B c) (Q i)) (R : Arms G X Y A s)
    (bs : ∀ c, B c ⊆ S) (qs : ∀ i, Q i ⊆ S) (asub : ∀ j, A j ⊆ S) :
    ∃ (A' : J → Set V) (s' : J → V) (K₀ : Finset C),
      Arms G X Y A' s' ∧ (∀ j, A' j ⊆ S) ∧
      (univ \ K₀).card ≤ Fintype.card J ∧
      (∀ c ∈ K₀, ∀ j, Disjoint (B c) (A' j)) ∧
      ∀ i, i ∉ (univ.filter fun i => ∃ j, s' j ∈ Q i) → ∀ j, Disjoint (Q i) (A' j) := by
  have inside : ∀ z, Sum.elim B Q z ⊆ S := by
    rintro (c | i)
    · exact bs c
    · exact qs i
  obtain ⟨A',s',arms,sub,cover⟩ := R.reroute (P.sum D sep) inside asub
  let K₀ := univ.filter fun c => ¬ ∃ j, s' j ∈ B c
  refine ⟨A',s',K₀,arms,sub,?_,?_,?_⟩
  · -- Disjointness of the base reserves prevents double counting a start.
    apply le_trans _ ((incident_lower P s').trans (card_le_univ _))
    apply card_le_card
    intro c hc
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra none
    exact (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨mem_univ _,none⟩)
  · intro c hc j
    apply Set.disjoint_left.mpr
    intro z hz hj
    exact (mem_filter.mp hc).2 (cover (.inl c) j ⟨z,hz,hj⟩)
  · intro i hi j
    apply Set.disjoint_left.mpr
    intro z hz hj
    exact hi (mem_filter.mpr ⟨mem_univ _,cover (.inr i) j ⟨z,hz,hj⟩⟩)

end GNRS.Augment
