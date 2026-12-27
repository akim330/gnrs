import Proofs.Combinatorics.GNRSStripRanks

/-!
# Consecutive rail cells around a window

Use the original blocks on both straight sections and the whole
central mesh cell at either bend. Thus all required connections
are present, with no internal overlap between ordinary blocks and
with the only repeated cell at the start and end of the rail.
-/

noncomputable section
namespace GNRS.Strip.Marks
open SimpleGraph Disc Set List

variable {V : Type*} {G : SimpleGraph V} {S R : Set V} {p w h k : ℕ}
  {M : Belt G S p w h k} (m : Marks M R) {l n r t : ℕ}

def pad (l n r : ℕ) :=
  if 0 < r ∧ r < n+1 then nodes (m.block true (column l n r))
  else if n+1 < r ∧ r < 2*n+2 then nodes (m.block false (column l n r))
  else M.cell (column l n r) k

lemma pad_upper (room : l+n+1 < w) (hr : r ≤ n+1) :
    nodes (m.block true (column l n r)) ⊆ m.pad l n r := by
  have bound := col_bounds l n r
  unfold pad
  split_ifs
  · exact Subset.rfl
  · omega
  exact m.side _ (by omega)

lemma pad_lower (room : l+n+1 < w) (hr : n+1 ≤ r) :
    nodes (m.block false (column l n r)) ⊆ m.pad l n r := by
  have bound := col_bounds l n r
  unfold pad
  split_ifs
  · omega
  · exact Subset.rfl
  exact m.side _ (by omega)

lemma pad_in (room : l+n+1 < w) (r : ℕ) :
    m.pad l n r ⊆ M.cell (column l n r) k := by
  have bound := col_bounds l n r
  unfold pad
  split_ifs
  · exact m.side _ (by omega)
  · exact m.side _ (by omega)
  exact Subset.rfl

lemma pad_close (l n : ℕ) : m.pad l n (2*n+2) = m.pad l n 0 := by
  simp [pad,column,show ¬2*n+2 < n+1 by omega,show ¬2*n+2 ≤ n+1 by omega]

lemma pad_conn (room : l+n+1 < w) (r : ℕ) : (G.induce (m.pad l n r)).Connected := by
  have x : column l n r < w := lt_of_le_of_lt (col_bounds l n r).2 room
  have c (s) : (G.induce (nodes (m.block s (column l n r)))).Connected :=
    chain_connected (m.chain s x) (List.ne_nil_of_mem (m.point s x))
  unfold pad
  by_cases u : 0 < r ∧ r < n+1
  · rw [ite_eq_left u]
    exact c true
  rw [ite_eq_right u]
  by_cases d : n+1 < r ∧ r < 2*n+2
  · rw [ite_eq_left d]
    exact c false
  rw [ite_eq_right d]
  exact M.conn x (by have := M.below; omega)

lemma pad_dis (room : l+n+1 < w) (hr : r ≤ 2*n+2) (ht : t ≤ 2*n+2)
    (ne : r ≠ t) (left : r ≠ 0 ∨ t ≠ 2*n+2) (right : r ≠ 2*n+2 ∨ t ≠ 0) :
    Disjoint (m.pad l n r) (m.pad l n t) := by
  have a := lt_of_le_of_lt (col_bounds l n r).2 room
  have b := lt_of_le_of_lt (col_bounds l n t).2 room
  by_cases eq : column l n r = column l n t
  · rcases col_same hr ht ne left right eq with ⟨u,v⟩|⟨u,v⟩
    · rw [pad,pad,ite_eq_left u,ite_eq_right (show ¬ (0 < t ∧ t < n+1) by omega),
        ite_eq_left v,eq]
      exact m.dis b
    rw [pad,pad,ite_eq_right (show ¬ (0 < r ∧ r < n+1) by omega),ite_eq_left u,
      ite_eq_left v,eq]
    exact (m.dis b).symm
  exact (cell_off (M := M) a b eq).mono (m.pad_in room r) (m.pad_in room t)

lemma pad_touch (room : l+n+1 < w) (hr : r < 2*n+2) :
    Touch G (m.pad l n r) (m.pad l n (r+1)) := by
  by_cases h : r < n+1
  · have u := m.pad_upper room h
    rw [upper_step l h] at u
    have bound := col_bounds l n (r+1)
    rw [upper_step l h] at bound
    exact (m.hor true (i := column l n r) (by omega)).mono (m.pad_upper room h.le) u
  have u := m.pad_lower room (le_of_not_gt h)
  rw [lower_step l (by omega) hr] at u
  have bound := col_bounds l n r
  rw [lower_step l (by omega) hr] at bound
  exact (m.hor false (i := column l n (r+1)) (by omega)).symm.mono u
    (m.pad_lower room (by omega))

lemma pad_gate (room : l+n+1 < w) (i : Fin (2*n)) :
    m.gate l n i ∈ m.pad l n ((ranks n).rank i) := by
  have col : slot l i < w := (slot_in l i).2.trans room
  unfold gate
  split
  · exact m.pad_upper room (by simp only [ranks]; split <;> omega) (m.point true col)
  exact m.pad_lower room (by simp only [ranks]; split <;> omega) (m.point false col)

#print axioms pad
#print axioms pad_upper
#print axioms pad_lower
#print axioms pad_in
#print axioms pad_close
#print axioms pad_conn
#print axioms pad_dis
#print axioms pad_touch
#print axioms pad_gate
end GNRS.Strip.Marks
