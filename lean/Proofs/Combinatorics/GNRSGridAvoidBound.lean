module

public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Fintype.Powerset

/-!
# Counting columns that meet many paths

A column is described by the subset of the `t` paths it meets. If
more than `2^t * (d*t)` columns each meet at least `r` paths, one
pattern of size at least `r` occurs on more than `d*t` columns.
Only the contact relation is needed for this counting step.
-/

@[expose] public section

namespace GNRS.Grid
open Finset
open scoped Classical

/-- Budget of columns that may still meet many paths when no large
common set of contacts occurs. -/
def bad (d t : ℕ) := 2^t * (d*t)

/-- If the budget is exceeded, there are at least `r` paths and
`d*t` columns meeting in every pair. The case `d*t = 0` is allowed. -/
lemma many_contacts {V : Type*} {h t r d : ℕ} (P : Fin t → Set V) (Q : Fin h → Set V)
    (many : bad d t <
      (univ.filter fun j => r ≤ (univ.filter fun i => (P i ∩ Q j).Nonempty).card).card) :
    ∃ (I : Finset (Fin t)) (J : Finset (Fin h)), r ≤ I.card ∧ d*t ≤ J.card ∧
      ∀ i ∈ I, ∀ j ∈ J, (P i ∩ Q j).Nonempty := by
  let hit (j : Fin h) := univ.filter fun i => (P i ∩ Q j).Nonempty
  let heavy := univ.filter fun j => r ≤ (hit j).card
  have large : #(univ : Finset (Finset (Fin t))) * (d*t) < #heavy := by
    rw [card_univ,Fintype.card_finset,Fintype.card_fin]
    exact many
  obtain ⟨I,_,more⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun j _ => mem_univ (hit j)) large
  -- A member of the fiber certifies the size of its pattern even
  -- when the required number of columns is zero.
  obtain ⟨j,hj⟩ := card_pos.mp ((Nat.zero_le _).trans_lt more)
  obtain ⟨inHeavy,eq⟩ := mem_filter.mp hj
  refine ⟨I,heavy.filter fun l => hit l = I,?_,more.le,?_⟩
  · rw [← eq]
    exact (mem_filter.mp inHeavy).2
  intro i hi l hl
  rw [← (mem_filter.mp hl).2] at hi
  exact (mem_filter.mp hi).2
end GNRS.Grid
