import Proofs.Combinatorics.GNRSStripSwap

/-!
# Simultaneous swapped links

Expose the two ends of each crossing as columns in the upper grid.
Take the corresponding columns in the lower grid in their own
increasing order. The links join columns 2i and 2i+1 in reverse order.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Set

variable {V : Type*} {G : SimpleGraph V} {D : Set V} {A : Bool → ℕ → Set V}
  {w q : ℕ}

/-- A central region and grid columns joined across the central seam.
True means the upper grid and false means the lower grid. -/
structure Links (G : SimpleGraph V) (D : Set V) (A : Bool → ℕ → Set V) (w q : ℕ) where
  col : Bool → ℕ → ℕ
  thread : ℕ → Set V
  bound : ∀ s ⦃i⦄, i < 2*q → col s i < w
  inc : ∀ s ⦃i j⦄, i < j → j < 2*q → col s i < col s j
  conn : ∀ ⦃i⦄, i < 2*q → (G.induce (thread i)).Connected
  sub : ∀ ⦃i⦄, i < 2*q → thread i ⊆ D
  dis : ∀ ⦃i j⦄, i < 2*q → j < 2*q → i ≠ j → Disjoint (thread i) (thread j)
  top : ∀ ⦃i⦄, i < 2*q → Touch G (A true (col true i)) (thread i)
  odd : ∀ ⦃i⦄, i < q → Touch G (A false (col false (2*i+1))) (thread (2*i))
  even : ∀ ⦃i⦄, i < q → Touch G (A false (col false (2*i))) (thread (2*i+1))

/-- A swap in each of several disjoint subintervals of the width.
All the central supports lie in D and are disjoint as vertex sets. -/
structure Sequence (G : SimpleGraph V) (D : Set V) (A : Bool → ℕ → Set V) (w q : ℕ) where
  left : Fin q → ℕ
  right : Fin q → ℕ
  zone : Fin q → Set V
  bounded : ∀ i, right i < w
  sorted : ∀ ⦃i j⦄, i < j → right i < left j
  sub : ∀ i, zone i ⊆ D
  dis : ∀ ⦃i j⦄, i ≠ j → Disjoint (zone i) (zone j)
  swap : ∀ i, Swap G (zone i) (A true) (A false) (left i) (right i)

namespace Sequence

variable (S : Sequence G D A w q) {i j : ℕ}

/-- Forget the local coordinates using the parity of the new
column. Unused coordinates outside the rectangle are immaterial. -/
def col (s : Bool) (i : ℕ) :=
  if h : i/2 < q then
    let R := S.swap ⟨i/2,h⟩
    if i%2 = 0 then if s then R.a else R.c
    else if s then R.b else R.d
  else 0

def thread (i : ℕ) :=
  if h : i/2 < q then
    let R := S.swap ⟨i/2,h⟩
    if i%2 = 0 then R.P else R.Q
  else ∅

lemma limits (s : Bool) (hi : i < 2*q) :
    S.left ⟨i/2,by omega⟩ ≤ S.col s i ∧ S.col s i ≤ S.right ⟨i/2,by omega⟩ := by
  obtain ⟨a,b,c,d,e,f⟩ := (S.swap ⟨i/2,by omega⟩).limits
  unfold col
  rw [dite_eq_left (show i/2 < q by omega)]
  dsimp only
  split_ifs <;> omega

lemma inc (s : Bool) (ij : i < j) (hj : j < 2*q) : S.col s i < S.col s j := by
  by_cases h : i/2 < j/2
  · exact lt_of_le_of_lt (S.limits s (i := i) (by omega)).2
      (lt_of_lt_of_le (S.sorted (i := ⟨i/2,by omega⟩) (j := ⟨j/2,by omega⟩) h)
        (S.limits s hj).1)
  have eq : (⟨i/2,by omega⟩ : Fin q) = ⟨j/2,by omega⟩ := Fin.ext (by dsimp; omega)
  unfold col
  rw [dite_eq_left (show i/2 < q by omega),dite_eq_left (show j/2 < q by omega)]
  dsimp only
  rw [eq,ite_eq_left (show i%2 = 0 by omega),ite_eq_right (show j%2 ≠ 0 by omega)]
  have h := (S.swap ⟨j/2,by omega⟩).limits
  cases s
  · exact h.2.2.2.2.1
  exact h.2.1

lemma subset (hi : i < 2*q) : S.thread i ⊆ S.zone ⟨i/2,by omega⟩ := by
  unfold thread
  rw [dite_eq_left (show i/2 < q by omega)]
  dsimp only
  split
  · exact (S.swap _).subP
  exact (S.swap _).subQ

lemma disjoint (hi : i < 2*q) (hj : j < 2*q) (ne : i ≠ j) :
    Disjoint (S.thread i) (S.thread j) := by
  by_cases h : i/2 = j/2
  · have eq : (⟨i/2,by omega⟩ : Fin q) = ⟨j/2,by omega⟩ := Fin.ext h
    unfold thread
    rw [dite_eq_left (show i/2 < q by omega),dite_eq_left (show j/2 < q by omega)]
    dsimp only
    rw [eq]
    split_ifs
    · omega
    · exact (S.swap _).dis
    · exact (S.swap _).dis.symm
    omega
  exact (S.dis (i := ⟨i/2,by omega⟩) (j := ⟨j/2,by omega⟩)
    (fun eq => h (congrArg Fin.val eq))).mono (S.subset hi) (S.subset hj)

def links : Links G D A w q where
  col := S.col
  thread := S.thread
  bound s _ hi := lt_of_le_of_lt (S.limits s hi).2 (S.bounded _)
  inc s _ _ h k := S.inc s h k
  conn i hi := by
    unfold thread
    rw [dite_eq_left (show i/2 < q by omega)]
    dsimp only
    by_cases h : i%2 = 0
    · rw [ite_eq_left h]
      exact (S.swap _).connP
    rw [ite_eq_right h]
    exact (S.swap _).connQ
  sub _ hi := (S.subset hi).trans (S.sub _)
  dis _ _ hi hj ne := S.disjoint hi hj ne
  top i hi := by
    unfold thread col
    simp only [dite_eq_left (show i/2 < q by omega),ite_true]
    split
    · exact (S.swap _).first
    exact (S.swap _).second
  odd i hi := by
    unfold thread col
    simp only [show (2*i)/2 = i by omega,show (2*i+1)/2 = i by omega,
      dite_eq_left hi,show 2*i%2 = 0 by omega,ite_eq_right (show (2*i+1)%2 ≠ 0 by omega),
      ite_true,Bool.false_eq_true,ite_false]
    rw [show (⟨2*i/2,by omega⟩ : Fin q) = ⟨i,hi⟩ from Fin.ext (by dsimp; omega),
      show (⟨(2*i+1)/2,by omega⟩ : Fin q) = ⟨i,hi⟩ from Fin.ext (by dsimp; omega)]
    exact (S.swap _).third
  even i hi := by
    unfold thread col
    simp only [show (2*i)/2 = i by omega,show (2*i+1)/2 = i by omega,
      dite_eq_left hi,show 2*i%2 = 0 by omega,ite_eq_right (show (2*i+1)%2 ≠ 0 by omega),
      ite_true,Bool.false_eq_true,ite_false]
    rw [show (⟨2*i/2,by omega⟩ : Fin q) = ⟨i,hi⟩ from Fin.ext (by dsimp; omega),
      show (⟨(2*i+1)/2,by omega⟩ : Fin q) = ⟨i,hi⟩ from Fin.ext (by dsimp; omega)]
    exact (S.swap _).fourth

end Sequence

#print axioms Links
#print axioms Sequence
#print axioms Sequence.col
#print axioms Sequence.thread
#print axioms Sequence.limits
#print axioms Sequence.inc
#print axioms Sequence.subset
#print axioms Sequence.disjoint
#print axioms Sequence.links
end GNRS.Strip
