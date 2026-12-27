import Proofs.Combinatorics.GNRSBendSurfaceTarget

/-!
# Changing the cyclic cut of a pattern

For the old cut u and new cut o, the only split a single block
can suffer is between the columns strictly before o and those
from o onward. Choose a half of each row avoiding this split.
Since the two blocks of a row are separated, we pay this
factor of two only once.
-/
noncomputable section
open scoped Classical
namespace GNRS.Bend
open SimpleGraph Grid.Route

universe u
variable {V : Type u} {G : SimpleGraph V} {n p k l t q r s i j a b : ℕ}
  {M N : Family n} {o u v x y c d e z : Fin n} {σ τ : ℕ → ℕ}

namespace Surface

variable {X Y Z : Fin k → Fin n}

/-- All columns in X precede all those in Y. -/
def Before (u : Fin n) (X Y : Fin k → Fin n) :=
  ∀ i j, clock u (X i) < clock u (Y j)

/-- The whole block lies before the new cut in the old order. -/
def Early (u o : Fin n) (X : Fin k → Fin n) :=
  ∀ i, clock u (X i) < clock u o

/-- The whole block lies at or after the new cut. -/
def Late (u o : Fin n) (X : Fin k → Fin n) :=
  ∀ i, clock u o ≤ clock u (X i)

/-- Such a block has exactly the same internal order in both readings. -/
def Whole (u o : Fin n) (X : Fin k → Fin n) := Early u o X ∨ Late u o X

theorem Before.trans (h : Before u X Y) (g : Before u Y Z) : Before u X Z :=
  fun i j => (h i i).trans (g i j)

theorem Before.early (h : Before u X Y) (e : Early u o Y) : Early u o X :=
  fun i => (h i i).trans (e i)

theorem Before.late (h : Before u X Y) (e : Late u o X) : Late u o Y :=
  fun i => (e i).trans (h i i).le

theorem Before.rotate_early (h : Before u X Y) (e : Early u o Y) : Before o X Y := by
  intro i j
  exact clock_lt_of_between ((between_clock u).mpr (.inr (.inl ⟨h i j,e j⟩)))

theorem Before.rotate_late (h : Before u X Y) (e : Late u o X) : Before o X Y :=
  fun i j => clock_rotate (e i) (h i j)

theorem Late.before (h : Late u o X) (e : Early u o Y) : Before o X Y := by
  intro i j
  have l := h i
  have r := e j
  unfold clock at l r ⊢
  split_ifs at * <;> omega

theorem Whole.rotate (h : Whole u o X) {i j : Fin k} (e : clock u (X i) < clock u (X j)) :
    clock o (X i) < clock o (X j) := by
  rcases h with h|h
  · exact clock_lt_of_between ((between_clock u).mpr (.inr (.inl ⟨e,h j⟩)))
  exact clock_rotate (h i) e

theorem Whole.mono (h : Whole u o X) (m : StrictMono (clock u ∘ X)) :
    StrictMono (clock o ∘ X) :=
  fun _ _ e => h.rotate (m e)

theorem Whole.anti (h : Whole u o X) (m : StrictAnti (clock u ∘ X)) :
    StrictAnti (clock o ∘ X) :=
  fun _ _ e => h.rotate (m e)

theorem halve (u o : Fin n) (X : Fin k → Fin n)
    (order : StrictMono (clock u ∘ X) ∨ StrictAnti (clock u ∘ X)) (wide : 2*p ≤ k) :
    ∃ f : Fin p → Fin k, StrictMono f ∧ Whole u o (X ∘ f) := by
  let lo (i : Fin p) : Fin k := ⟨i.val,by omega⟩
  let hi (i : Fin p) : Fin k := ⟨p+i.val,by omega⟩
  have a : StrictMono lo := fun _ _ h => h
  have b : StrictMono hi := fun _ _ h => Nat.add_lt_add_left h _
  have le (i j : Fin p) : lo i < hi j := by change i.val < p+j.val; omega
  rcases order with inc|dec
  · by_cases all : Early u o (X ∘ lo)
    · exact ⟨lo,a,.inl all⟩
    unfold Early at all
    push Not at all
    obtain ⟨i,h⟩ := all
    exact ⟨hi,b,.inr (fun j => h.trans (inc (le i j)).le)⟩
  by_cases all : Late u o (X ∘ lo)
  · exact ⟨lo,a,.inr all⟩
  unfold Late at all
  push Not at all
  obtain ⟨i,h⟩ := all
  exact ⟨hi,b,.inl (fun j => (dec (le i j)).trans h)⟩

/-- At most one of the two blocks can straddle the new cut. -/
theorem halve_row (o : Fin n) (A : Row M u k) (order : A.Up ∨ A.Down) (wide : 2*p ≤ k) :
    ∃ f : Fin p → Fin k, StrictMono f ∧ Whole u o (A.x ∘ f) ∧ Whole u o (A.y ∘ f) := by
  by_cases all : Early u o A.x
  · obtain ⟨f,inc,hy⟩ := halve u o A.y order wide
    exact ⟨f,inc,.inl (fun i => all (f i)),hy⟩
  unfold Early at all
  push Not at all
  obtain ⟨i,h⟩ := all
  obtain ⟨f,inc,hx⟩ := halve u o A.x (.inl A.first) wide
  exact ⟨f,inc,hx,.inr (fun j => h.trans (A.apart i (f j)).le)⟩

#print axioms Before
#print axioms Early
#print axioms Late
#print axioms Whole
#print axioms Before.trans
#print axioms Before.early
#print axioms Before.late
#print axioms Before.rotate_early
#print axioms Before.rotate_late
#print axioms Late.before
#print axioms Whole.rotate
#print axioms Whole.mono
#print axioms Whole.anti
#print axioms halve
#print axioms halve_row

end Surface
end GNRS.Bend
