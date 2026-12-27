import Proofs.Combinatorics.GNRSStripMarks

/-!
# Ranks around a pair of straight banks

Number the inner columns from l+1 through l+n. Read them in
increasing order above and decreasing order below. Rank zero and
the last rank are the two copies of the spare bar at l. Rank n+1
is the spare bar at the opposite end.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Set List

variable {V : Type*} {G : SimpleGraph V} {S R : Set V} {p w h k : ℕ}
  {M : Belt G S p w h k} {l n r t : ℕ}

/-- At each gate skip the spare bar immediately before its bank. -/
def ranks (n : ℕ) : Ranks (2*n) where
  last := 2*n+2
  turn := n+1
  lt := by omega
  pos := by omega
  rank i := if i.val < n then i.val+1 else i.val+2
  mono i j ij := by dsimp only; split_ifs <;> omega
  start i := by split <;> omega
  stop i := by split <;> omega
  avoid i := by split <;> omega

def column (l n r : ℕ) := if r ≤ n+1 then l+r else l+(2*n+2-r)

lemma col_bounds (l n r : ℕ) : l ≤ column l n r ∧ column l n r ≤ l+n+1 := by
  unfold column
  split <;> omega

lemma col_up (l : ℕ) (rt : r < t) (hi : t ≤ n+1) :
    column l n r < column l n t := by
  unfold column
  split_ifs <;> omega

lemma col_down (l : ℕ) (lo : n+1 ≤ r) (rt : r < t) (hi : t ≤ 2*n+2) :
    column l n t < column l n r := by
  unfold column
  split_ifs <;> omega

lemma upper_step (l : ℕ) (h : r < n+1) : column l n (r+1) = column l n r + 1 := by
  unfold column
  split_ifs <;> omega

lemma lower_step (l : ℕ) (lo : n+1 ≤ r) (hi : r < 2*n+2) :
    column l n r = column l n (r+1) + 1 := by
  unfold column
  split_ifs <;> omega

/-- Each gate lies on an ordinary block, strictly between the bends. -/
def slot (l : ℕ) (i : Fin (2*n)) := column l n ((ranks n).rank i)

lemma slot_in (l : ℕ) (i : Fin (2*n)) :
    l+1 ≤ slot l i ∧ slot l i < l+n+1 := by
  unfold slot column ranks
  dsimp only
  split_ifs <;> omega

lemma slot_top {i : Fin (2*n)} (l : ℕ) (hi : i.val < n) :
    slot l i = l+1+i.val := by
  simp only [slot,ranks,column,ite_eq_left hi]
  split <;> omega

lemma slot_bottom {i : Fin (2*n)} (l : ℕ) (hi : n ≤ i.val) :
    slot l i = l+(2*n-i.val) := by
  simp only [slot,ranks,column,ite_eq_right hi.not_gt]
  split <;> omega

lemma col_same (hr : r ≤ 2*n+2) (ht : t ≤ 2*n+2) (ne : r ≠ t)
    (left : r ≠ 0 ∨ t ≠ 2*n+2) (right : r ≠ 2*n+2 ∨ t ≠ 0)
    (eq : column l n r = column l n t) :
    (0 < r ∧ r < n+1) ∧ (n+1 < t ∧ t < 2*n+2) ∨
    (n+1 < r ∧ r < 2*n+2) ∧ (0 < t ∧ t < n+1) := by
  unfold column at eq
  split_ifs at eq <;> omega

namespace Marks
variable (m : Marks M R)

/-- One pin per block, read in the normalized perimeter order. -/
def gate (l n : ℕ) (i : Fin (2*n)) :=
  if i.val < n then m.pin true (slot l i) else m.pin false (slot l i)

lemma gate_mem (room : l+n+1 < w) (i : Fin (2*n)) :
    m.gate l n i ∈ m.rim (l+1) (l+n+1) := by
  have b := slot_in l i
  unfold gate rim
  rw [List.mem_append,List.mem_reverse,arc_mem,arc_mem]
  split
  · exact .inl ⟨slot l i,b.1,b.2,m.point _ (by omega)⟩
  exact .inr ⟨slot l i,b.1,b.2,m.point _ (by omega)⟩

end Marks

#print axioms ranks
#print axioms column
#print axioms col_bounds
#print axioms col_up
#print axioms col_down
#print axioms upper_step
#print axioms lower_step
#print axioms slot
#print axioms slot_in
#print axioms slot_top
#print axioms slot_bottom
#print axioms col_same
#print axioms Marks.gate
#print axioms Marks.gate_mem
end GNRS.Strip
