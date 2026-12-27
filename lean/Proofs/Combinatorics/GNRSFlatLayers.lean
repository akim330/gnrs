module

public import Proofs.Combinatorics.GNRSFlatScreen

/-!
# Nested clean windows

Apply the packing alternative simultaneously at several depths. A
bounded set of deleted vertices and a bounded number of discarded
windows suffice at every depth. The windows may be arbitrarily wide.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc

variable {V ι : Type*} {G : SimpleGraph V} {T : Set V} {k d l : ℕ}

/-- Each window has d concentric buffer layers. All the vertices of a
window belong to T and different windows are disjoint. -/
structure Layers (T : Set V) (ι : Type*) (d : ℕ) where
  zone : ℕ → ι → Set V
  mono : ∀ ⦃l m⦄, l ≤ m → m ≤ d → ∀ i, zone l i ⊆ zone m i
  marked : ∀ i, zone d i ⊆ T
  apart : ∀ i j, i ≠ j → Disjoint (zone d i) (zone d j)

namespace Layers

variable (A : Layers T ι d)

/-- Use the next depth as a buffer. -/
def layer (h : l < d) : Windows T ι where
  core := A.zone l
  box := A.zone (l+1)
  inside := A.mono (Nat.le_succ _) h
  marked i := (A.mono h.le le_rfl i).trans (A.marked i)
  apart i j ne := (A.apart i j ne).mono (A.mono h le_rfl i) (A.mono h le_rfl j)

/-- No layer supplies a packing of order k. This is the input
obtained by routing a clique in the presence of such a packing. -/
def Sparse (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ l, ∀ h : l < d, ∀ P : Finset ((A.layer h).Arc G), Windows.Packed P → P.card < k

/-- Keep track of the two types of exceptions before excluding the
windows actually hit by the union of all vertex sets. -/
private theorem gather (sparse : A.Sparse G k) (m : ℕ) (hd : m ≤ d) :
    ∃ (Z : Finset V) (E : Finset ι), Z.card ≤ m*k ∧ E.card ≤ m*(4*k) ∧
      ∀ i ∉ E, ∀ l, ∀ h : l < d, l < m → ∀ ⦃x y U⦄,
        (A.layer h).Jump G i x y U → Disjoint U (Z : Set V) → False := by
  induction m with
  | zero => exact ⟨∅,∅,by simp,by simp,fun _ _ _ _ lt => (Nat.not_lt_zero _ lt).elim⟩
  | succ m ih =>
    obtain ⟨Z,E,small,bound,keep⟩ := ih (by omega)
    rcases (A.layer hd).pack_or_screen G k with ⟨P,pack,large⟩ | ⟨Z',E',a,b,extra⟩
    · exact ((sparse m hd P pack).not_ge large).elim
    refine ⟨Z ∪ Z',E ∪ E',?_,?_,?_⟩
    · rw [Nat.succ_mul]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add small a.le)
    · rw [Nat.succ_mul]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add bound b.le)
    intro i ok l h lt x y U jump clear
    simp only [Finset.mem_union,not_or] at ok
    rw [Finset.coe_union,Set.disjoint_union_right] at clear
    rcases (Nat.le_of_lt_succ lt).eq_or_lt with rfl | earlier
    · exact (extra i ok.2).2 jump clear.2
    exact keep i ok.1 l h earlier jump clear.1

/-- The clean windows retain every marked layer. No jump avoiding Z
escapes even a single layer. -/
structure Clean (G : SimpleGraph V) (Z : Set V) (i : ι) : Prop where
  clear : Disjoint (A.zone d i) Z
  guard : ∀ l, ∀ h : l < d, (A.layer h).Isolated G Z i

/-- A single deletion set works for every surviving window. -/
theorem screen (sparse : A.Sparse G k) :
    ∃ (Z : Finset V) (E : Finset ι), Z.card ≤ d*k ∧ E.card ≤ 5*(d*k) ∧
      ∀ i ∉ E, A.Clean G Z i := by
  obtain ⟨Z,E,small,bound,keep⟩ := A.gather sparse d le_rfl
  cases isEmpty_or_nonempty ι with
  | inl empty => exact ⟨∅,∅,by simp,by simp,fun i => isEmptyElim i⟩
  | inr ne =>
    obtain ⟨a⟩ := ne
    have owner (v : V) : ∃ i, ∀ j, v ∈ A.zone d j → j = i := by
      by_cases hit : ∃ i, v ∈ A.zone d i
      · obtain ⟨i,h⟩ := hit
        exact ⟨i,fun j hj => by_contra fun bad => Set.disjoint_left.mp (A.apart j i bad) hj h⟩
      exact ⟨a,fun j hj => (hit ⟨j,hj⟩).elim⟩
    choose label own using owner
    refine ⟨Z,E ∪ Z.image label,small,?_,?_⟩
    · have extra := Finset.card_union_le E (Z.image label)
      have n : (Z.image label).card ≤ Z.card := Finset.card_image_le
      rw [Nat.mul_left_comm] at bound
      omega
    intro i hi
    simp only [Finset.mem_union,not_or] at hi
    have free : Disjoint (A.zone d i) (Z : Set V) := Set.disjoint_left.mpr
      (fun v hv hz => hi.2 (Finset.mem_image.mpr ⟨v,hz,(own v i hv).symm⟩))
    exact ⟨free,fun l h => ⟨free.mono_left (A.mono h le_rfl i),keep i hi.1 l h h⟩⟩

end Layers
end GNRS.Flat
