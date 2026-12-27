import Proofs.Combinatorics.GNRSAugmentReroute

/-!
# Reroute only a chosen subfamily

The inactive paths already avoid all arms. Keep them fixed while
performing KTW's diverse rerouting on selected paths and selected arms.
The per-index containment in `reroute` makes the new paths disjoint
from all inactive paths as well. Only the selected index sets have to
be finite, and either index family may have unused labels.
-/

noncomputable section
open scoped Classical
namespace GNRS.Augment
open SimpleGraph Disc

variable {V I J C : Type*} {G : SimpleGraph V} {X Y : Set V}
  {Q : I → Set V} {major minor : I → V} {A : J → Set V} {start : J → V}
  {color : V → C} {i : I} {j : J}

/-- The surviving arm belongs to L. Outside D we keep the same
reserves, so no new vertex is drawn from an unselected arm. -/
theorem reroute_on_fixed (P : Pairs G X Q major minor) (R : Arms G X Y A start)
    (D : Finset I) (L : Finset J) (size : 2 * D.card < L.card)
    (off : ∀ i, i ∉ D → ∀ j, Disjoint (Q i) (A j))
    (color : V → C) (diff : ∀ i, color (major i) ≠ color (minor i)) :
    ∃ (Q' : I → Set V) (a b : I → V) (j : J), j ∈ L ∧ Pairs G X Q' a b ∧
      (∀ i, color (a i) = color (major i)) ∧ (∀ i, color (a i) ≠ color (b i)) ∧
      (∀ i, Q' i ⊆ Q i ∪ ⋃ k ∈ L, A k) ∧ (∀ i, Disjoint (Q' i) (A j)) ∧
      ∀ i, i ∉ D → Q' i = Q i ∧ a i = major i ∧ b i = minor i := by
  have pairs : Pairs G X (fun i : D => Q i) (fun i => major i) (fun i => minor i) :=
    ⟨fun i => P.conn i,fun i => P.ends i,fun _ _ ne => P.disjoint (fun e => ne (Subtype.ext e))⟩
  have arms : Arms G X Y (fun j : L => A j) (fun j => start j) :=
    R.restrict ⟨Subtype.val,Subtype.val_injective⟩
  obtain ⟨U,d,e,j,r,tag,different,small,away⟩ :=
    reroute pairs arms (by simpa only [Fintype.card_coe] using size) color (fun i => diff i)
  let Q' := fun i => if h : i ∈ D then U ⟨i,h⟩ else Q i
  let a := fun i => if h : i ∈ D then d ⟨i,h⟩ else major i
  let b := fun i => if h : i ∈ D then e ⟨i,h⟩ else minor i
  have sub (i) : Q' i ⊆ Q i ∪ ⋃ k ∈ L, A k := by
    by_cases h : i ∈ D
    · rw [show Q' i = U ⟨i,h⟩ from dite_eq_left h]
      have p := small ⟨i,h⟩
      rw [Set.iUnion_subtype] at p
      exact p
    rw [show Q' i = Q i from dite_eq_right h]
    exact Set.subset_union_left

  -- A mixed pair of indices is disjoint because the active replacement
  -- is contained in the old reserve together with the selected arms.
  have mixed {i k : I} (ne : i ≠ k) (inactive : k ∉ D) : Disjoint (Q' i) (Q' k) := by
    rw [show Q' k = Q k from dite_eq_right inactive]
    exact (Set.disjoint_union_left.mpr ⟨P.disjoint ne,
      Set.disjoint_iUnion_left.mpr fun j =>
        Set.disjoint_iUnion_left.mpr fun _ => (off k inactive j).symm⟩).mono_left (sub i)
  refine ⟨Q',a,b,j,j.property,⟨?_,?_,?_⟩,?_,?_,sub,?_,?_⟩
  · intro i
    by_cases h : i ∈ D
    · rw [show Q' i = U ⟨i,h⟩ from dite_eq_left h]
      exact r.conn ⟨i,h⟩
    rw [show Q' i = Q i from dite_eq_right h]
    exact P.conn i
  · intro i
    by_cases h : i ∈ D
    · simpa only [Q',a,b,dite_eq_left h] using r.ends ⟨i,h⟩
    simpa only [Q',a,b,dite_eq_right h] using P.ends i
  · intro i k ne
    by_cases hi : i ∈ D
    · by_cases hk : k ∈ D
      · rw [show Q' i = U ⟨i,hi⟩ from dite_eq_left hi,
          show Q' k = U ⟨k,hk⟩ from dite_eq_left hk]
        exact r.disjoint (fun h => ne (congrArg Subtype.val h))
      exact mixed ne hk
    exact (mixed ne.symm hi).symm
  · intro i
    by_cases h : i ∈ D
    · simpa only [a,dite_eq_left h] using tag ⟨i,h⟩
    simp [a,h]
  · intro i
    by_cases h : i ∈ D
    · simpa only [a,b,dite_eq_left h] using different ⟨i,h⟩
    simpa only [a,b,dite_eq_right h] using diff i
  · intro i
    by_cases h : i ∈ D
    · simpa only [Q',dite_eq_left h] using away ⟨i,h⟩
    simpa only [Q',dite_eq_right h] using off i h j

  · intro i hi
    simp [Q',a,b,hi]

/-- Forget the fixed-index equalities for the common interface used
to augment a leap pattern. -/
theorem reroute_on (P : Pairs G X Q major minor) (R : Arms G X Y A start)
    (D : Finset I) (L : Finset J) (size : 2 * D.card < L.card)
    (off : ∀ i, i ∉ D → ∀ j, Disjoint (Q i) (A j))
    (color : V → C) (diff : ∀ i, color (major i) ≠ color (minor i)) :
    ∃ (Q' : I → Set V) (a b : I → V) (j : J), j ∈ L ∧ Pairs G X Q' a b ∧
      (∀ i, color (a i) = color (major i)) ∧ (∀ i, color (a i) ≠ color (b i)) ∧
      (∀ i, Q' i ⊆ Q i ∪ ⋃ k ∈ L, A k) ∧ ∀ i, Disjoint (Q' i) (A j) := by
  obtain ⟨Q',a,b,j,hj,q,tag,different,sub,away,_⟩ :=
    reroute_on_fixed P R D L size off color diff
  exact ⟨Q',a,b,j,hj,q,tag,different,sub,away⟩

#print axioms reroute_on_fixed
#print axioms reroute_on

end GNRS.Augment
