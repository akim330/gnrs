import Proofs.Combinatorics.GNRSFlagBoundary

/-!
# Parity on a boundary component

A color that does not change across a corner changes an even number
of times on each component. Count exits from a particular color.
Inside it the corner matching pairs every flag and the edge matching
pairs every flag except the exits. This needs no orientability.
-/

noncomputable section
open scoped Classical
namespace GNRS.Vortex.FlagMap
open Finset

variable {I : Type*}

/-- A finite set invariant under a fixed-point-free involution has
even cardinality. Remove the two members of one pair at a time. -/
lemma paired (p : I → I) (inv : Function.Involutive p) (ne : ∀ i, p i ≠ i)
    (S : Finset I) (stable : ∀ i ∈ S, p i ∈ S) : ∃ n : ℕ, S.card = 2*n := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | ⟨x,hx⟩
    · exact ⟨0,by rw [h]; rfl⟩
    have sub : {x, p x} ⊆ S := insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr (stable x hx)⟩
    have lt : S \ {x,p x} ⊂ S := ssubset_iff.mpr ⟨x,by simp [insert_subset_iff,hx]⟩
    have rest (i) (hi : i ∈ S \ {x,p x}) : p i ∈ S \ {x,p x} := by
      obtain ⟨mem,out⟩ := mem_sdiff.mp hi
      refine mem_sdiff.mpr ⟨stable _ mem, ?_⟩
      rw [mem_insert,mem_singleton] at out ⊢
      rintro (h | h)
      · exact out (.inr ((inv i).symm.trans (congrArg p h)))
      · exact out (.inl (inv.injective h))
    obtain ⟨n,h⟩ := ih _ lt rest
    have add := card_sdiff_add_card_eq_card sub
    rw [h, card_pair (ne x).symm] at add
    exact ⟨n+1,by omega⟩

variable {W L : Type*} {G : SimpleGraph W} (D : FlagMap G I)
  {R : Set (Sym2 W)}

/-- Flags on one component whose edge move leaves the given color. -/
def exits [Fintype I] (R : Set (Sym2 W)) (z : D.boundary R) (f : I → L) (l : L) :
    Finset I :=
  univ.filter fun i => D.place R i = z ∧ f i = l ∧ f (D.mate R i) ≠ l

lemma mem_exits [Fintype I] {z : D.boundary R} {f : I → L} {l : L} {i : I} :
    i ∈ D.exits R z f l ↔ D.place R i = z ∧ f i = l ∧ f (D.mate R i) ≠ l := by
  simp [exits]

lemma exits_even [Fintype I] (z : D.boundary R) (f : I → L)
    (hc : ∀ i, f (D.c i) = f i) (l : L) :
    ∃ n : ℕ, (D.exits R z f l).card = 2*n := by
  let S := univ.filter fun i => D.place R i = z ∧ f i = l
  have body := paired D.c D.cc D.fc S (by
    intro i hi
    simpa only [S,mem_filter,D.place_c,hc,mem_univ,true_and] using hi)
  let T := S.filter fun i => f (D.mate R i) = l
  have core := paired (D.mate R) (D.mate_mate R) (D.mate_ne R) T (by
    intro i hi
    simp only [T,S,mem_filter,D.place_mate,D.mate_mate,mem_univ,true_and] at hi ⊢
    exact ⟨⟨hi.1.1,hi.2⟩,hi.1.2⟩)
  have eq : D.exits R z f l = S \ T := by
    ext i
    simp only [S,T,mem_exits,mem_sdiff,mem_filter,mem_univ,true_and]
    tauto
  obtain ⟨n,hn⟩ := body
  obtain ⟨m,hm⟩ := core
  rw [eq,card_sdiff_of_subset (filter_subset _ _),hn,hm]
  exact ⟨n-m,(Nat.mul_sub _ _ _).symm⟩

/-- Every exit is paired with at least one further exit of the same
color on the same boundary component. -/
lemma second_exit [Finite I] {f : I → L} (hc : ∀ i, f (D.c i) = f i)
    (i : I) (leaves : f (D.mate R i) ≠ f i) :
    ∃ j, j ≠ i ∧ D.place R j = D.place R i ∧ f j = f i ∧ f (D.mate R j) ≠ f i := by
  let := Fintype.ofFinite I
  let S := D.exits R (D.place R i) f (f i)
  have hi : i ∈ S := D.mem_exits.mpr ⟨rfl,rfl,leaves⟩
  obtain ⟨n,hn⟩ := D.exits_even (D.place R i) f hc (f i)
  have pos : 0 < S.card := card_pos.mpr ⟨i,hi⟩
  change S.card = 2*n at hn
  have h : 0 < (S.erase i).card := by rw [card_erase_of_mem hi]; omega
  obtain ⟨j,hj⟩ := card_pos.mp h
  exact ⟨j,(mem_erase.mp hj).1,D.mem_exits.mp (mem_erase.mp hj).2⟩

#print axioms paired
#print axioms mem_exits
#print axioms exits_even
#print axioms second_exit

end GNRS.Vortex.FlagMap
