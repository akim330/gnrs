import Proofs.Combinatorics.GNRSBendHandle

/-!
# Reserving end intervals of a row for two ladders

Use the first d+1 interior bars of each outer ladder, starting
at its exposed end. The two bars just inside the middle ladder
supply spare cut columns. None of the selected indices is a
corner or a spare column.
-/

namespace GNRS.Flat.Channel.Fan
variable {n w l m z r d i j : ℕ}

/-- The outer corners l,r and internal cuts m,z, all in the old numbering. -/
structure Selection (w l m z r d : ℕ) : Prop where
  left : l+d+2 ≤ m
  middle : m+3 ≤ z
  right : z+d+2 ≤ r
  bound : r < w

/-- A bank between a spare cut and an inner corner, together with
the column assigned to each horizontal path. -/
structure Bank (n : ℕ) where
  spare : Fin n
  outer : Fin n
  inner : Fin n
  rail : ℕ → Fin n

namespace Selection

def up (l s : ℕ) := l+1+s
def down (r s : ℕ) := r-1-s

variable (h : Selection w l m z r d)

/-- The unused tail is sent to the last corner. Every actual
index is at most r. -/
def slot (s : ℕ) : Fin w := ⟨min s r,lt_of_le_of_lt (min_le_right ..) h.bound⟩

theorem value (ir : i ≤ r) : (h.slot i).val = i := min_eq_left ir

theorem before (ij : i < j) (jr : j ≤ r) : h.slot i < h.slot j := by
  apply Fin.mk_lt_mk.mpr
  exact (min_eq_left (ij.le.trans jr)).trans_lt (ij.trans_eq (min_eq_left jr).symm)

include h

theorem lm : l < m := by have := h.left; omega
theorem mz : m < z := by have := h.middle; omega
theorem zr : z < r := by have := h.right; omega

theorem up_mem (i) (id : i ≤ d) : l < up l i ∧ up l i < m := by
  have := h.left
  unfold up
  omega

theorem down_mem (i) (id : i ≤ d) : z < down r i ∧ down r i < r := by
  have := h.right
  unfold down
  omega

omit h in
theorem up_lt (ij : i < j) : up l i < up l j := Nat.add_lt_add_left ij _

theorem down_lt (ij : i < j) (jd : j ≤ d) : down r j < down r i := by
  have := h.right
  unfold down
  omega

omit h in
theorem up_inj (i) (_ : i ≤ d) (j) (_ : j ≤ d) (ne : i ≠ j) : up l i ≠ up l j :=
  fun e => ne (Nat.add_left_cancel e)

theorem down_inj (i) (id : i ≤ d) (j) (jd : j ≤ d) (ne : i ≠ j) : down r i ≠ down r j := by
  rcases lt_or_gt_of_ne ne with t|t
  · exact (h.down_lt t jd).ne'
  exact (h.down_lt t id).ne

omit h

/-- Positions to the left of the middle ladder. -/
def early (f : Fin w → Fin n) : Bank n where
  spare := f (h.slot (m+1))
  outer := f (h.slot m)
  inner := f (h.slot l)
  rail s := f (h.slot (up l s))

/-- Positions to the right of the middle ladder. -/
def late (f : Fin w → Fin n) : Bank n where
  spare := f (h.slot (z-1))
  outer := f (h.slot z)
  inner := f (h.slot r)
  rail s := f (h.slot (down r s))

#print axioms value
#print axioms before
#print axioms lm
#print axioms mz
#print axioms zr
#print axioms up_mem
#print axioms down_mem
#print axioms up_lt
#print axioms down_lt
#print axioms up_inj
#print axioms down_inj
#print axioms early
#print axioms late
end Selection
end GNRS.Flat.Channel.Fan
