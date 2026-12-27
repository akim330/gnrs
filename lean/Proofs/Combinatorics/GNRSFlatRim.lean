import Proofs.Combinatorics.GNRSFlatSpokes

/-!
# Concentric rectangular perimeters

The top edge of each perimeter supplies one branch for each chosen
column, in column order. A branch extends rightwards up to the next
chosen column. The final branch goes all the way around the other
three sides, stopping just before the first column.
-/

namespace GNRS.Flat.Spokes
open SimpleGraph Disc Set

variable {V : Type*} {G : SimpleGraph V} {w h m n x y : ℕ}
  {M : Mesh G w h} {D : Set V} {g : Fin m → V} (A : Spokes M D g x y n)

def first : Fin n := ⟨0,by have := A.size; omega⟩
def last : Fin n := ⟨n-1,by have := A.size; omega⟩

/-- Ends of the rectangle at depth i. -/
def l (_A : Spokes M D g x y n) (i : Fin n) := x+i.val
def r (_A : Spokes M D g x y n) (i : Fin n) := x+side n-i.val
def t (_A : Spokes M D g x y n) (i : Fin n) := y+i.val
def b (_A : Spokes M D g x y n) (i : Fin n) := y+side n-i.val

theorem cols (i j : Fin n) :
    x ≤ A.l i ∧ A.l i < A.col j ∧ A.col j < A.r i ∧ A.r i ≤ x+side n ∧ A.r i < w := by
  have := A.low j
  have := A.high j
  have := A.width
  unfold l r
  unfold side at *
  omega

theorem rows (i : Fin n) :
    y ≤ A.t i ∧ A.t i < A.b i ∧ A.b i ≤ y+side n ∧ A.b i < h := by
  have := A.height
  unfold t b
  unfold side at *
  omega

theorem extremes (j : Fin n) :
    A.col A.first ≤ A.col j ∧ A.col j ≤ A.col A.last := by
  exact ⟨A.inc.monotone (show A.first ≤ j by have : A.first.val = 0 := rfl; omega),
    A.inc.monotone (show j ≤ A.last by have : A.last.val = n-1 := rfl; omega)⟩

theorem ne_last {j : Fin n} (h : j ≠ A.last) : j.val+1 < n := by
  have : A.last.val = n-1 := rfl
  omega

/-- The top edge allotted to j ends immediately before the next
column. The last top interval is treated separately. -/
def stop (j : Fin n) :=
  if h : j.val+1 < n then A.col ⟨j.val+1,h⟩-1 else A.col j

theorem reaches (j : Fin n) : A.col j ≤ A.stop j := by
  unfold stop
  split
  next h =>
    have := A.inc (show j < (⟨j.val+1,h⟩ : Fin n) from Nat.lt_succ_self _)
    omega
  exact le_rfl

theorem before {j k : Fin n} (lt : j < k) : A.stop j < A.col k := by
  have h : j.val+1 < n := by omega
  have := A.inc.monotone (show (⟨j.val+1,h⟩ : Fin n) ≤ k from lt)
  have := A.inc lt
  rw [stop,dite_eq_left h]
  omega

theorem next {j k : Fin n} (eq : j.val+1 = k.val) : A.stop j+1 = A.col k := by
  have h : j.val+1 < n := by omega
  have := A.inc (show j < k by omega)
  rw [stop,dite_eq_left h,show (⟨j.val+1,h⟩ : Fin n) = k from Fin.ext eq]
  omega

theorem limit (j : Fin n) : A.stop j ≤ A.col A.last := by
  by_cases hj : j = A.last
  · subst j
    rw [stop,dite_eq_right (show ¬ A.last.val+1 < n by have : A.last.val = n-1 := rfl; omega)]
  exact (A.before (show j < A.last by have := A.ne_last hj; have : A.last.val = n-1 := rfl; omega)).le

/-- The portion assigned to the last column, connecting the two
ends of the top edge along the remaining sides. -/
def back (i : Fin n) :=
  M.rect (A.col A.last) (A.r i) (A.t i) (A.t i) ∪
  M.rect (A.r i) (A.r i) (A.t i) (A.b i) ∪
  M.rect (A.l i) (A.r i) (A.b i) (A.b i) ∪
  M.rect (A.l i) (A.l i) (A.t i) (A.b i) ∪
  M.rect (A.l i) (A.col A.first-1) (A.t i) (A.t i)

/-- The part of branch (i,j) on its perimeter. -/
def rim (i j : Fin n) :=
  if j = A.last then A.back i else M.rect (A.col j) (A.stop j) (A.t i) (A.t i)

theorem center (i j : Fin n) : M.cell (A.col j) (A.t i) ⊆ A.rim i j := by
  unfold rim
  split
  next eq =>
    subst j
    have := A.cols i A.last
    exact fun _ h => .inl (.inl (.inl (.inl (M.sub_rect le_rfl (by omega) le_rfl le_rfl h))))
  exact M.sub_rect le_rfl (A.reaches j) le_rfl le_rfl

/-- The closing edge of each perimeter is present. -/
theorem wrap (i : Fin n) : Touch G (A.rim i A.last) (A.rim i A.first) := by
  have := A.cols i A.first
  have := A.rows i
  have e := M.hor (x := A.col A.first-1) (y := A.t i) (by omega) (by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ A.col A.first by omega)] at e
  refine e.mono ?_ (A.center _ _)
  rw [rim,ite_eq_left rfl]
  exact fun _ h => .inr (M.sub_rect (by omega) le_rfl le_rfl le_rfl h)

theorem across (i j k : Fin n) (eq : j.val+1 = k.val) :
    Touch G (A.rim i j) (A.rim i k) := by
  have := A.cols i k
  have := A.rows i
  have step := A.next eq
  have e := M.hor (x := A.stop j) (y := A.t i) (by omega) (by omega)
  rw [step] at e
  refine e.mono ?_ (A.center _ _)
  rw [rim,ite_eq_right (show j ≠ A.last by have : A.last.val = n-1 := rfl; omega)]
  exact M.sub_rect (A.reaches j) le_rfl le_rfl le_rfl

theorem down (i k j : Fin n) (eq : i.val+1 = k.val) :
    Touch G (A.rim i j) (A.rim k j) := by
  have := A.cols i j
  have := A.rows k
  have step : A.t i+1 = A.t k := by unfold t; omega
  have e := M.ver (x := A.col j) (y := A.t i) (by omega) (by omega)
  rw [step] at e
  exact e.mono (A.center _ _) (A.center _ _)

#print axioms center
#print axioms wrap
#print axioms across
#print axioms down

end GNRS.Flat.Spokes
