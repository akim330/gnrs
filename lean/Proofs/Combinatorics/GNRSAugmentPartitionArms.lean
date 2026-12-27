import Proofs.Combinatorics.GNRSAugmentBasic
import Mathlib.Data.Finset.Card

/-!
# Choosing the arms in the leap augmentation argument

In `secSpaths.tex` (Lemma `lem:augmentleap`), let D be the path indices
with an endpoint used by some arm. There are at least `D.card` and at
most `2 * D.card` such arms. The lower bound follows by disjointness
of the paths, the upper bound by distinctness of the arm starts.
Consequently the chosen family can include every such arm. At most
`D.card + 1` new terminals are needed.
-/

namespace GNRS.Augment
open SimpleGraph Finset
open scoped Classical

variable {V I J : Type*} [Fintype I] [Fintype J]
    {G : SimpleGraph V} {X Y : Set V} {Q : I → Set V} {a b : I → V}
    {A : J → Set V} {s : J → V} {k : ℕ}
    (P : Pairs G X Q a b) (R : Arms G X Y A s)

include P in
/-- No single starting vertex can witness incidence for two paths.
Choose one incident arm per path, including when no path is hit. -/
lemma incident_lower (s : J → V) :
    (univ.filter (fun i => ∃ j, s j ∈ Q i)).card ≤
      (univ.filter (fun j => ∃ i, s j ∈ Q i)).card := by
  let D := univ.filter (fun i => ∃ j, s j ∈ Q i)
  let E := univ.filter (fun j => ∃ i, s j ∈ Q i)
  have hit (i : D) : ∃ j : E, s j ∈ Q i := by
    obtain ⟨j,hj⟩ := (mem_filter.mp i.2).2
    exact ⟨⟨j,mem_filter.mpr ⟨mem_univ _,i,hj⟩⟩,hj⟩
  choose f hf using hit
  have inj : Function.Injective f := by
    intro i j eq
    apply Subtype.ext
    by_contra ne
    have mem := hf i
    rw [eq] at mem
    exact Set.disjoint_left.mp (P.disjoint ne) mem (hf j)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj


variable [DecidableEq V]
include P R

/-- Every incident arm starts at one of the two displayed endpoints
of a hit path, not merely somewhere in its reserve. -/
lemma incident_starts :
    (univ.filter (fun j => ∃ i, s j ∈ Q i)).image s ⊆
      (univ.filter (fun i => ∃ j, s j ∈ Q i)).image a ∪
      (univ.filter (fun i => ∃ j, s j ∈ Q i)).image b := by
  intro v hv
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  obtain ⟨i,hi⟩ := (mem_filter.mp hj).2
  have hit : i ∈ univ.filter (fun i => ∃ j, s j ∈ Q i) :=
    mem_filter.mpr ⟨mem_univ _,j,hi⟩
  apply mem_union.mpr
  rcases P.terminal hi (R.start_in j) with h | h
  · exact .inl (mem_image.mpr ⟨i,hit,h.symm⟩)
  exact .inr (mem_image.mpr ⟨i,hit,h.symm⟩)

/-- All arms meeting the paired endpoints fit inside the prescribed
number of arms. -/
lemma incident_upper :
    (univ.filter (fun j => ∃ i, s j ∈ Q i)).card ≤
      2 * (univ.filter (fun i => ∃ j, s j ∈ Q i)).card := by
  rw [← card_image_of_injective _ R.injective, two_mul]
  exact (card_le_card (incident_starts P R)).trans
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))

/-- The arm subfamily can retain *all* the common endpoints from the
source. Each retained common endpoint saves a place in the terminal set. -/
theorem choose_all_arms (size : Fintype.card J = 2*k-1)
    (num : Fintype.card I = k-1) (hk : 1 ≤ k) :
    let D := univ.filter (fun i => ∃ j, s j ∈ Q i)
    ∃ L : Finset J, L.card = 2*D.card+1 ∧
      (univ.image a ∪ univ.image b ∪ L.image s).card ≤ 2*(k-1)+(D.card+1) ∧
      ∀ j, (∃ i, s j ∈ Q i) → j ∈ L := by
  intro D
  let E := univ.filter (fun j => ∃ i, s j ∈ Q i)
  let ends := univ.image a ∪ univ.image b
  have count : D.card ≤ k-1 := by
    exact (card_le_univ D).trans_eq num
  have enough : 2*D.card+1 ≤ (univ : Finset J).card := by
    rw [card_univ,size]
    omega
  obtain ⟨L,keep,_,card⟩ := exists_subsuperset_card_eq (subset_univ E)
    (Nat.le_succ_of_le (incident_upper P R)) enough
  refine ⟨L,card,?_,fun j h => keep (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  have contained : E.image s ⊆ ends ∩ L.image s := by
    refine subset_inter ?_ (image_subset_image keep)
    exact (incident_starts P R).trans
      (union_subset_union (image_subset_image (subset_univ _)) (image_subset_image (subset_univ _)))
  have overlap : D.card ≤ (ends ∩ L.image s).card :=
    (incident_lower P s).trans ((card_image_of_injective E R.injective).symm.le.trans
      (card_le_card contained))
  have total : ends.card ≤ 2*(k-1) := by
    rw [two_mul,← num,← card_univ]
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  change L.card = 2*D.card+1 at card
  have id := card_union_add_card_inter ends (L.image s)
  rw [card_image_of_injective _ R.injective] at id
  change (ends ∪ L.image s).card ≤ _
  omega

/-- The two numerical inputs to the partition step. -/
theorem choose_arms (size : Fintype.card J = 2*k-1)
    (num : Fintype.card I = k-1) (hk : 1 ≤ k) :
    let D := univ.filter (fun i => ∃ j, s j ∈ Q i)
    ∃ L : Finset J, L.card = 2*D.card+1 ∧
      (univ.image a ∪ univ.image b ∪ L.image s).card ≤ 2*(k-1)+(D.card+1) := by
  obtain ⟨L,len,h,_⟩ := choose_all_arms P R size num hk
  exact ⟨L,len,h⟩

#print axioms incident_lower
#print axioms incident_starts
#print axioms incident_upper
#print axioms choose_all_arms
#print axioms choose_arms

end GNRS.Augment
