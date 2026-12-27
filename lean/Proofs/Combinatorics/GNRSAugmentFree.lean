module

public import Proofs.Combinatorics.GNRSAugmentClear
public import Proofs.Combinatorics.GNRSAugmentLinkage
public import Proofs.Combinatorics.GNRSAugmentPartitionIndexed
public import Proofs.Combinatorics.GNRSAugmentRerouteOn

/-!
# Freeing one arm while preserving separation

We work with one Boolean test per base path. The test values are needed
only on terminals. After selecting the arms we form the partition on the
possible new endpoints, reroute within that selection, and recover the
distance bounds from the major colors. This is the combinatorial step
of KTW, `secSpaths.tex`, Lemma `augmentleap`.
-/

@[expose] public section

namespace GNRS.Augment
open SimpleGraph Finset
open scoped Classical

variable {V C I J : Type*} {G : SimpleGraph V} {S X Y : Set V}
  {B : C → Set V} {p q : C → V} {Q : I → Set V} {a b : I → V}
  {A : J → Set V} {s : J → V} {k l : ℕ}

/-- In a selected union, each terminal is either an old endpoint or
the unique terminal of one of the selected arms. This is why the bound
on the number of relevant colors need only count these vertices. -/
lemma endpoint_mem [Fintype I] (D : Pairs G X Q a b) (R : Arms G X Y A s)
    {L : Finset J} {i : I} {z : V} (x : z ∈ X) (hz : z ∈ Q i ∪ ⋃ j ∈ L, A j) :
    z ∈ univ.image a ∪ univ.image b ∪ L.image s := by
  rcases hz with old | arm
  · apply mem_union.mpr
    left
    rcases D.terminal old x with rfl | rfl
    · exact mem_union_left _ (mem_image_of_mem a (mem_univ i))
    · exact mem_union_right _ (mem_image_of_mem b (mem_univ i))
  · obtain ⟨j,hj,hz⟩ := Set.mem_iUnion₂.mp arm
    exact mem_union_right _ (mem_image.mpr ⟨j,hj,(R.terminal hz x).symm⟩)

/-- Choose base tests to keep, disjoint new pairs and a spare path in S.
The new pairs have distance at least l, both across each pair and
between different major endpoints. The base paths themselves never
change. -/
theorem free [Fintype C] [DecidableEq C] [Fintype I] [Fintype J]
    (test : C → V → Bool) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (P : Pairs G X B p q) (D : Pairs G X Q a b) (sep : ∀ c i, Disjoint (B c) (Q i))
    (R : Arms G X Y A s) (bs : ∀ c, B c ⊆ S) (qs : ∀ i, Q i ⊆ S) (asub : ∀ j, A j ⊆ S)
    (num : Fintype.card I = k - 1) (size : Fintype.card J = 2*k - 1)
    (long : ∀ i, 2*k*l ≤ d test univ (a i) (b i))
    (far : Pairwise fun i j => 2*k*l ≤ d test univ (a i) (a j)) :
    ∃ K : Finset C, (univ \ K).card ≤ (2*k - 1)*l ∧
      ∃ (Q' : I → Set V) (u v : I → V) (W : Set V),
        Pairs G X Q' u v ∧ (∀ i, Q' i ⊆ S) ∧
        (∀ c ∈ K, ∀ i, Disjoint (B c) (Q' i)) ∧
        (∀ i, l ≤ d test K (u i) (v i)) ∧ (Pairwise fun i j => l ≤ d test K (u i) (u j)) ∧
        Spare G S X Y W ∧ (∀ c ∈ K, Disjoint (B c) W) ∧ ∀ i, Disjoint (Q' i) W := by
  -- Normalize the arms before choosing which extra paths must move.
  obtain ⟨A',s',K₀,R',as',lost,base,off⟩ := clear P D sep R bs qs asub
  rw [size] at lost
  let H := univ.filter fun i => ∃ j, s' j ∈ Q i
  have ht : H.card ≤ k - 1 := (card_le_univ _).trans_eq num
  obtain ⟨L,count,small⟩ := choose_arms D R' size num hk
  let T := univ.image a ∪ univ.image b ∪ L.image s'
  have mem (i : I) : a i ∈ T :=
    mem_union_left _ (mem_union_left _ (mem_image_of_mem a (mem_univ i)))
  -- There is room to merge all close classes without merging two majors.
  obtain ⟨K,keep,loss,spaced,diff,maj⟩ :=
    partition_pairs test hk hl ht (subset_univ K₀) lost small mem num far long
  have enough : 2 * H.card < L.card := by rw [count]; exact Nat.lt_succ_self _
  obtain ⟨Q',u,v,j,_,E,same,different,sub,away⟩ :=
    reroute_on D R' H L enough off (color test K) diff
  -- Both ends of each rerouted path still occur in the finite set T.
  have left (i : I) : u i ∈ T := endpoint_mem D R' (E.major_in i) (sub i (E.major_mem i))
  have right (i : I) : v i ∈ T := endpoint_mem D R' (E.minor_in i) (sub i (E.minor_mem i))
  obtain ⟨long',far'⟩ := spaced.recover maj left right different same
  obtain ⟨W,w,path⟩ := spare (R'.conn j) (as' j)
    ⟨_,R'.start_mem j,R'.start_in j⟩ (R'.hit j)
  refine ⟨K,loss,Q',u,v,W,E,?_,?_,long',far',path,
    fun c hc => (base c (keep hc) j).mono_right w,fun i => (away i).mono_right w⟩
  · intro i z hz
    rcases sub i hz with old | arm
    · exact qs i old
    obtain ⟨r,_,hr⟩ := Set.mem_iUnion₂.mp arm
    exact as' r hr
  · -- Both the old pair and every selected arm avoid retained base paths.
    intro c hc i
    apply Set.disjoint_left.mpr
    intro z hz hi
    rcases sub i hi with old | arm
    · exact Set.disjoint_left.mp (sep c i) hz old
    obtain ⟨r,_,hr⟩ := Set.mem_iUnion₂.mp arm
    exact Set.disjoint_left.mp (base c (keep hc) r) hz hr
end GNRS.Augment
