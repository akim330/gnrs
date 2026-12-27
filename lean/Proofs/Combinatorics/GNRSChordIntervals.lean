import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Packing the rank intervals of long jumps

Choose an interval with earliest right endpoint. All intervals not
strictly to its right contain that point. If fewer than `b` intervals
contain it, deleting those intervals leaves enough to continue the
packing. Coincident endpoints and repeated intervals are allowed.
-/

namespace GNRS.Chord
open Finset

/-- A sufficient number of intervals to obtain `q` in strict order
or `b` with a common point. -/
def intervalBound (q b : ℕ) : ℕ := q*b

lemma le_intervalBound {q b : ℕ} (qpos : 0 < q) : b ≤ intervalBound q b :=
  Nat.le_mul_of_pos_left b qpos

/-- Induct on the desired packing size within an arbitrary remaining
set. Keeping membership allows the newly chosen interval to be placed
before every member of the packing returned by induction. -/
private lemma pack {q b N : ℕ} (a z : Fin N → ℕ) (proper : ∀ i, a i < z i)
    (qpos : 0 < q) (bpos : 0 < b) (S : Finset (Fin N)) (many : q*b ≤ S.card) :
    (∃ f : Fin q → Fin N, (∀ i, f i ∈ S) ∧ ∀ i j, i < j → z (f i) < a (f j)) ∨
    ∃ I : Finset (Fin N), b ≤ I.card ∧ ∀ i ∈ I, ∀ j ∈ I, a i ≤ z j := by
  induction q, qpos using Nat.le_induction generalizing S with
  | base =>
    change 1 * b ≤ S.card at many
    rw [Nat.one_mul] at many
    obtain ⟨x,hx⟩ := card_pos.mp (bpos.trans_le many)
    exact Or.inl ⟨fun _ => x,fun _ => hx,fun i j ij => by omega⟩
  | succ q pos ih =>
    rw [Nat.succ_mul] at many
    obtain ⟨x,hx,first⟩ := S.exists_min_image z (card_pos.mp (by omega))
    let after (i) := i ≠ x ∧ z x < a i
    let I := S.filter fun i => ¬ after i
    by_cases enough : b ≤ I.card
    · refine Or.inr ⟨I,enough,?_⟩
      intro i hi j hj
      apply le_trans _ (first j (mem_filter.mp hj).1)
      by_cases same : i = x
      · exact same ▸ (proper i).le
      exact le_of_not_gt fun lt => (mem_filter.mp hi).2 ⟨same,lt⟩
    have count : (S.filter after).card + I.card = S.card :=
      card_filter_add_card_filter_not after
    rcases ih (S.filter after) (by omega) with ⟨f,mem,order⟩ | overlap
    · refine Or.inl ⟨Fin.cons x f,?_,?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact hx
        | succ i => exact (mem_filter.mp (mem i)).1
      intro i j ij
      cases j using Fin.cases with
      | zero => exact (not_lt_of_ge (Fin.zero_le i) ij).elim
      | succ j =>
        cases i using Fin.cases with
        | zero => exact (mem_filter.mp (mem j)).2.2
        | succ i => exact order i j (Fin.succ_lt_succ_iff.mp ij)
    · exact Or.inr overlap

/-- Extract strictly successive intervals or a common overlapping
family. Indices are unrestricted in the input. -/
theorem intervals {q b N : ℕ} (a z : Fin N → ℕ) (proper : ∀ i, a i < z i)
    (many : intervalBound q b ≤ N) (qpos : 0 < q) (bpos : 0 < b) :
    (∃ f : Fin q → Fin N, ∀ i j, i < j → z (f i) < a (f j)) ∨
    ∃ I : Finset (Fin N), b ≤ I.card ∧ ∀ i ∈ I, ∀ j ∈ I, a i ≤ z j := by
  have size : q*b ≤ #(univ : Finset (Fin N)) := by
    rw [card_univ,Fintype.card_fin]
    exact many
  rcases pack a z proper qpos bpos univ size with ⟨f,_,order⟩ | overlap
  · exact Or.inl ⟨f,order⟩
  · exact Or.inr overlap

#print axioms intervalBound
#print axioms le_intervalBound
#print axioms intervals
end GNRS.Chord
