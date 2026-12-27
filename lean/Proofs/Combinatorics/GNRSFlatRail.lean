import Proofs.Combinatorics.GNRSFlatRect

/-!
# Grouping rail cells around the endpoints of a crossing

The crossing endpoints need not be equally spaced. Along each row
the unused cells before the next chosen column are added to the
preceding position. Each selected row remains a path of connected
branch sets, and the vertical edges at the selected columns remain.
-/

namespace GNRS.Flat.Mesh
open SimpleGraph Disc

variable {V : Type*} {G : SimpleGraph V} {w h p q l r : ℕ} {M : Mesh G w h}
  {i j x y z : ℕ}

/-- A list of 2q increasing column coordinates within [l,r]. -/
structure Rail (q l r : ℕ) where
  pos : ℕ → ℕ
  bound : ∀ ⦃i⦄, i < 2*q → l ≤ pos i ∧ pos i ≤ r
  inc : ∀ ⦃i j⦄, i < j → j < 2*q → pos i < pos j

namespace Rail

variable (R : Rail q l r)

/-- Include all the cells up to the next chosen position. -/
def stop (i : ℕ) := if i+1 < 2*q then R.pos (i+1)-1 else R.pos i

theorem lo (i) : R.pos i ≤ R.stop i := by
  unfold stop
  split
  next h => have := R.inc (show i < i+1 by omega) h; omega
  exact le_rfl

theorem hi (h : i < 2*q) : R.stop i ≤ r := by
  unfold stop
  split
  next g => exact (Nat.sub_le _ _).trans (R.bound g).2
  exact (R.bound h).2

theorem next (h : i+1 < 2*q) : R.stop i + 1 = R.pos (i+1) := by
  have := R.inc (show i < i+1 by omega) h
  simp only [stop,h,↓reduceIte]
  omega

theorem before (ij : i < j) (hj : j < 2*q) : R.stop i < R.pos j := by
  have eq := R.next (i := i) (by omega)
  rcases (show i+1 ≤ j from ij).eq_or_lt with rfl | lt
  · omega
  have := R.inc lt hj
  omega

/-- Contract one group in one row of the mesh. -/
def bag (M : Mesh G w h) (i y : ℕ) := M.rect (R.pos i) (R.stop i) y y

theorem start (M : Mesh G w h) (i y) : M.cell (R.pos i) y ⊆ R.bag M i y :=
  M.sub_rect le_rfl (R.lo i) le_rfl le_rfl

theorem sub (M : Mesh G w h) (hi : i < 2*q) {a b} (ay : a ≤ y) (yb : y ≤ b) :
    R.bag M i y ⊆ M.rect l r a b :=
  M.rect_mono (R.bound hi).1 (R.hi hi) ay yb

theorem conn (M : Mesh G w h) (rw : r < w) (hi : i < 2*q) (yh : y < h) :
    (G.induce (R.bag M i y)).Connected :=
  M.rect_conn (R.lo i) (lt_of_le_of_lt (R.hi hi) rw) le_rfl yh

theorem dis (M : Mesh G w h) (rw : r < w) (hi : i < 2*q) (hj : j < 2*q)
    (yh : y < h) (zh : z < h) (ne : i ≠ j ∨ y ≠ z) :
    Disjoint (R.bag M i y) (R.bag M j z) := by
  refine M.rect_dis (lt_of_le_of_lt (R.hi hi) rw) yh (lt_of_le_of_lt (R.hi hj) rw) zh ?_
  rcases lt_trichotomy i j with ij | eq | ji
  · exact .inl (R.before ij hj)
  · omega
  exact .inr (.inl (R.before ji hi))

theorem hor (M : Mesh G w h) (rw : r < w) (hi : i+1 < 2*q) (yh : y < h) :
    Touch G (R.bag M i y) (R.bag M (i+1) y) := by
  have e := R.next hi
  have right := R.start M (i+1) y
  rw [← e] at right
  have hx := (R.bound hi).2
  exact (M.hor (x := R.stop i) (by omega) yh).mono
    (M.sub_rect (R.lo i) le_rfl le_rfl le_rfl) right

theorem ver (M : Mesh G w h) (rw : r < w) (hi : i < 2*q) (yh : y+1 < h) :
    Touch G (R.bag M i y) (R.bag M i (y+1)) :=
  (M.ver (lt_of_le_of_lt (R.bound hi).2 rw) yh).mono (R.start M _ _) (R.start M _ _)

end Rail

/-- Interleave two data lists even when q is zero. Values after the
end of the list use the supplied default. -/
def weave {α : Type*} (fallback : α) (a b : Fin q → α) (i : ℕ) : α :=
  if h : i/2 < q then
    if i%2 = 0 then a ⟨i/2,h⟩ else b ⟨i/2,h⟩
  else fallback

theorem weave_even {α : Type*} (fallback : α) (a b : Fin q → α) (hi : i < q) :
    weave fallback a b (2*i) = a ⟨i,hi⟩ := by simp [weave,hi]

theorem weave_odd {α : Type*} (fallback : α) (a b : Fin q → α) (hi : i < q) :
    weave fallback a b (2*i+1) = b ⟨i,hi⟩ := by
  have eq : (2*i+1)/2 = i := by omega
  simp [weave,eq,hi]

theorem pair_index (hi : i < 2*q) : ∃ a < q, i = 2*a ∨ i = 2*a+1 :=
  ⟨i/2,by omega,by omega⟩

/-- Form each pair from the two positions provided for that switch. -/
def Rail.pair (a b : Fin q → ℕ) (order : ∀ i, l ≤ a i ∧ a i < b i ∧ b i ≤ r)
    (gap : ∀ i j, i < j → b i < a j) : Rail q l r where
  pos := weave 0 a b
  bound i hi := by
    obtain ⟨t,h,rfl | rfl⟩ := pair_index hi
    · rw [weave_even _ _ _ h]
      have := order ⟨t,h⟩
      omega
    rw [weave_odd _ _ _ h]
    have := order ⟨t,h⟩
    omega
  inc i j ij hj := by
    obtain ⟨u,hu,one⟩ := pair_index (ij.trans hj)
    obtain ⟨v,hv,two⟩ := pair_index hj
    have hu' := order ⟨u,hu⟩
    have hv' := order ⟨v,hv⟩
    rcases lt_or_eq_of_le (show u ≤ v by omega) with lt | rfl
    · have between := gap ⟨u,hu⟩ ⟨v,hv⟩ lt
      rcases one with rfl | rfl <;> rcases two with rfl | rfl <;>
        simp only [weave_even _ _ _ hu,weave_odd _ _ _ hu,weave_even _ _ _ hv,
          weave_odd _ _ _ hv] <;> omega
    rw [show i = 2*u by omega,show j = 2*u+1 by omega,weave_even _ _ _ hu,weave_odd _ _ _ hu]
    exact hu'.2.1

#print axioms Rail.pair
#print axioms Rail.dis
#print axioms Rail.hor

end GNRS.Flat.Mesh
