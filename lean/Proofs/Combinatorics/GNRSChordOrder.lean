import Proofs.Combinatorics.GNRSBendES
import Mathlib.Data.Nat.Dist

/-!
# Order remote contacts on one bank

Sort by the ranks of the active sites and ask for monotonicity,
in either direction, of the *positions* of the remote sites. Their
ranks need not be distinct. Thus even arbitrarily many remote ends
in one gap of the base transaction cause no loss of disjointness.
-/

namespace GNRS.Chord
open Bend Finset
open scoped Classical

variable {α : Type*} {q b : ℕ}

/-- Retain a prescribed number of indices with the same answer
to one yes-or-no question. -/
lemma half (I : Finset α) (P : α → Prop) (many : 2*b ≤ I.card) :
    ∃ J ⊆ I, b ≤ J.card ∧ ((∀ i ∈ J, P i) ∨ (∀ i ∈ J, ¬P i)) := by
  have total := card_filter_add_card_filter_not (s := I) P
  by_cases large : b ≤ (I.filter P).card
  · exact ⟨_, filter_subset P I, large, Or.inl fun _ h => (mem_filter.mp h).2⟩
  · exact ⟨_, filter_subset (fun i => ¬P i) I, by omega, Or.inr fun _ h => (mem_filter.mp h).2⟩

/-- Allow for both banks and for the two possible directions of
a monotone sequence of length twice the number of blocks. -/
def remoteBound (q : ℕ) := 2*((2*q-1)*(2*q-1)+1)

theorem remoteBound_pos (q : ℕ) : 0 < remoteBound q := by
  unfold remoteBound
  omega

/-- Choose a common bank before applying the finite Erdős–Szekeres
lemma. This prevents an interval between consecutive remote contacts
from passing through the active part of the other bank. -/
theorem ordered (I : Finset α) (x y : α → ℕ) (side : α → Prop)
    (hx : ∀ i ∈ I, ∀ j ∈ I, x i = x j → i = j)
    (hy : ∀ i ∈ I, ∀ j ∈ I, y i = y j → i = j)
    (hq : 0 < q) (many : remoteBound q ≤ I.card) :
    ∃ e : Fin (2*q) → α, (∀ i, e i ∈ I) ∧ StrictMono (x ∘ e) ∧
      (StrictMono (y ∘ e) ∨ StrictAnti (y ∘ e)) ∧
      ∀ i j, side (e i) ↔ side (e j) := by
  obtain ⟨J, sub, large, bank⟩ := half I side (b := (2*q-1)*(2*q-1)+1) many
  have ix : Function.Injective (fun i : J => x i) :=
    fun i j h => Subtype.ext (hx i (sub i.prop) j (sub j.prop) h)
  have iy : Function.Injective (fun i : J => y i) :=
    fun i j h => Subtype.ext (hy i (sub i.prop) j (sub j.prop) h)
  have size : (2*q-1)*(2*q-1) < Fintype.card J := by
    rw [Fintype.card_coe]
    exact large
  have same (i j : J) : side i ↔ side j := by
    rcases bank with yes | no
    · exact iff_of_true (yes i i.prop) (yes j j.prop)
    · exact iff_of_false (no i i.prop) (no j j.prop)
  rcases finite_es _ _ ix iy (s := 2*q) (t := 2*q) (by omega) (by omega) size with
    ⟨e, ex, ey⟩ | ⟨e, ex, ey⟩
  · exact ⟨fun i => e i, fun i => sub (e i).prop, ex, Or.inl ey, fun i j => same (e i) (e j)⟩
  · exact ⟨fun i => e i, fun i => sub (e i).prop, ex, Or.inr ey, fun i j => same (e i) (e j)⟩

/-- A lower bound on distance gives directed clearance once the
two ranks are in increasing order, even if the order is weak. -/
lemma clearance {x y : ℕ} (xy : x ≤ y) (gap : 2 ≤ Nat.dist x y) : x + 2 ≤ y := by
  rw [Nat.dist_eq_sub_of_le xy] at gap
  omega

/-- Distinct ranks follow from distance alone. -/
lemma ranks_ne {x y : ℕ} (gap : 2 ≤ Nat.dist x y) : x ≠ y := by
  rintro rfl
  simp at gap

#print axioms half
#print axioms remoteBound
#print axioms remoteBound_pos
#print axioms ordered
#print axioms clearance
#print axioms ranks_ne
end GNRS.Chord
