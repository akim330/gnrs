import Proofs.Combinatorics.GNRSChordTarget

/-!
# Reassembling an indexed leap pattern

The rerouted pairs have a fixed index type and an orientation recording
their major endpoints. To recover the unordered family in KTW's leap
definition, check that no two indices yield the same chord and extend
the major-endpoint map from those chords to all chords.
-/

namespace GNRS.Augment
open Bend

variable {n k l : ℕ} {I : Type*} {P : Family n} {a b : I → Fin n}

/-- Forget the orientation and index of each pair. -/
def chords [Fintype I] (a b : I → Fin n) : Family n :=
  Finset.univ.image fun i => ({a i,b i} : Bend.Chord n)

lemma mem_chords [Fintype I] {p : Bend.Chord n} :
    p ∈ chords a b ↔ ∃ i, p = {a i,b i} := by
  simp only [chords,Finset.mem_image,Finset.mem_univ,true_and,eq_comm]

/-- A common chord would in particular have a common endpoint. -/
lemma chords_inj (sep : Pairwise fun i j =>
    Disjoint ({a i,b i} : Bend.Chord n) {a j,b j}) :
    Function.Injective (fun i => ({a i,b i} : Bend.Chord n)) := by
  intro i j eq
  change ({a i,b i} : Bend.Chord n) = {a j,b j} at eq
  by_contra ne
  have left : a i ∈ ({a i,b i} : Bend.Chord n) := by simp
  exact Finset.disjoint_left.mp (sep ne) left (eq ▸ left)

/-- Reversing the two sites exchanges the witnesses on their opposite
open arcs. No restriction on the family is needed here. -/
private lemma reverse_distance (P : Family n) (x y : Fin n) :
    leapDistance P y x = leapDistance P x y := by
  classical
  unfold leapDistance
  congr 1
  ext p
  rw [Finset.mem_filter,Finset.mem_filter]
  apply and_congr_right
  intro _
  constructor <;> rintro ⟨u,hu,v,hv,first,second⟩ <;> exact ⟨v,hv,u,hu,second,first⟩

variable [Fintype I]

/-- The base family and the new chords have no endpoints in common.
Within the new family, endpoint disjointness gives uniqueness. -/
private lemma add_chords (pm : Matching P) (ne : ∀ i, a i ≠ b i)
    (sep : Pairwise fun i j => Disjoint ({a i,b i} : Bend.Chord n) {a j,b j})
    (free : ∀ i, ¬ Marked P (a i) ∧ ¬ Marked P (b i)) :
    Matching (P ∪ chords a b) ∧ Disjoint P (chords a b) := by
  have clear {q : Bend.Chord n} (hq : q ∈ chords a b) {x : Fin n} (hx : x ∈ q) :
      ¬ Marked P x := by
    obtain ⟨i,rfl⟩ := mem_chords.mp hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (free i).1
    · exact (free i).2
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with old | new
    · exact pm.two p old
    obtain ⟨i,rfl⟩ := mem_chords.mp new
    exact Finset.card_pair (ne i)
  · intro p q hp hq x xp xq
    rcases Finset.mem_union.mp hp with hp | hp <;>
      rcases Finset.mem_union.mp hq with hq | hq
    · exact pm.unique hp hq xp xq
    · exact (clear hq xq ⟨p,hp,xp⟩).elim
    · exact (clear hp xp ⟨q,hq,xq⟩).elim
    obtain ⟨i,rfl⟩ := mem_chords.mp hp
    obtain ⟨j,rfl⟩ := mem_chords.mp hq
    by_cases eq : i = j
    · rw [eq]
    exact (Finset.disjoint_left.mp (sep eq) xp xq).elim
  · apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨i,rfl⟩ := mem_chords.mp hq
    exact (free i).1 ⟨_,hp,by simp⟩

/-- Reconstruct the exact leap, with the first endpoint of each
indexed pair as its major endpoint. An arbitrary bank cut supplies
a value off the new family even if the index type is empty. -/
theorem assemble (pm : Matching P) (pt : Transaction P) (pp : Planar P)
    (num : Fintype.card I = k) (ne : ∀ i, a i ≠ b i)
    (sep : Pairwise fun i j => Disjoint ({a i,b i} : Bend.Chord n) {a j,b j})
    (free : ∀ i, ¬ Marked P (a i) ∧ ¬ Marked P (b i))
    (long : ∀ i, l ≤ leapDistance P (a i) (b i))
    (far : Pairwise fun i j => l ≤ leapDistance P (a i) (a j)) :
    Leap P (chords a b) k l := by
  obtain ⟨matching,disjoint⟩ := add_chords pm ne sep free
  refine ⟨matching,disjoint,pt,pp,?_,?_,?_⟩
  · rw [chords,Finset.card_image_of_injective _ (chords_inj sep),Finset.card_univ,num]
  · intro p hp x hx y hy diff
    obtain ⟨i,rfl⟩ := mem_chords.mp hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (diff rfl).elim
    · exact long i
    · rw [reverse_distance]
      exact long i
    · exact (diff rfl).elim
  obtain ⟨o,_⟩ := pt
  let c (i : I) : Bend.Chord n := {a i,b i}
  let t := Function.extend c a (fun _ => o)
  have pick (i : I) : t {a i,b i} = a i := (chords_inj sep).extend_apply a (fun _ => o) i
  refine ⟨t,?_,?_⟩
  · intro p hp
    obtain ⟨i,rfl⟩ := mem_chords.mp hp
    rw [pick]
    simp
  · intro p hp q hq diff
    obtain ⟨i,rfl⟩ := mem_chords.mp hp
    obtain ⟨j,rfl⟩ := mem_chords.mp hq
    rw [pick,pick]
    exact far (fun eq => diff (congrArg c eq))

#print axioms chords
#print axioms mem_chords
#print axioms chords_inj
#print axioms reverse_distance
#print axioms add_chords
#print axioms assemble

end GNRS.Augment
