import Proofs.Combinatorics.GNRSVortexSlots
import Proofs.Combinatorics.GNRSPolygonExpand

/-!
# Old corner adjacencies survive on the new perimeter

The boundary order on matching pairs respects every corner, in
either orientation. Thus if two old perimeter indices are consecutive
and both of their spokes were omitted from the retained graph, the
indices are consecutive in the new order. No correspondence of
orientations is required.
-/

noncomputable section
namespace GNRS.Vortex.FlagMap
open SimpleGraph Polygon

variable {W I : Type*} {G : SimpleGraph W} (D : FlagMap G I)
  [Finite I] {R : Set (Sym2 W)} {o x y : I}

/-- A traversal step reaches the next position, with a wrap at
the last position. In a one-position component the two positions
coincide and no adjacency is asserted. -/
lemma consecutive (n : ℕ) (hn : n ≤ D.span R o)
    (h : D.slot R o (D.visit R o n) ≠ D.slot R o (D.visit R o (n+1))) :
    (rim (D.span R o)).Adj (D.slot R o (D.visit R o n)) (D.slot R o (D.visit R o (n+1))) := by
  refine ⟨h, ?_⟩
  rcases hn.eq_or_lt with he | he
  · subst n
    right
    right
    rw [D.slot_visit R o _ le_rfl, D.visit_period]
    have hs := D.slot_visit R o 0 (Nat.zero_le _)
    exact ⟨hs, rfl⟩
  · left
    left
    rw [D.slot_visit R o _ he.le, D.slot_visit R o _ he]

/-- The forward step from a pair can start at either of its
two flags, depending on which one the traversal meets first. -/
lemma corner_at (n : ℕ) (hn : n ≤ D.span R o)
    (h : D.slot R o (D.visit R o n) ≠ D.slot R o (D.c (D.mate R (D.visit R o n)))) :
    (rim (D.span R o)).Adj (D.slot R o (D.visit R o n))
      (D.slot R o (D.c (D.mate R (D.visit R o n)))) := by
  rw [← D.visit_succ] at h ⊢
  exact D.consecutive n hn h

/-- The two incident pairs of a corner are adjacent if they differ. -/
theorem corner_adj (hx : D.place R x = D.place R o) (he : D.c x = y)
    (hne : D.slot R o x ≠ D.slot R o y) :
    (rim (D.span R o)).Adj (D.slot R o x) (D.slot R o y) := by
  subst y
  have forward {v : I} {k : ℕ} (hk : k ≤ D.span R o) (hv : v = D.mate R (D.visit R o k))
      (h : D.slot R o v ≠ D.slot R o (D.c v)) :
      (rim (D.span R o)).Adj (D.slot R o v) (D.slot R o (D.c v)) := by
    rw [hv, D.slot_mate (D.place_visit _ _ _)] at h ⊢
    exact D.corner_at k hk h
  let n := (D.slot R o x).val
  have hn : n ≤ D.span R o := Nat.le_of_lt_succ (Fin.isLt _)
  have spec : x = D.visit R o n ∨ x = D.mate R (D.visit R o n) := D.slot_spec hx
  rcases spec with h | h
  · obtain ⟨k, hk⟩ := D.visit_prev R o n
    have eq : D.c x = D.mate R (D.visit R o (k % (D.span R o + 1))) := by
      rw [D.visit_mod]
      exact (congrArg D.c h).trans hk
    have ne : D.slot R o (D.c x) ≠ D.slot R o (D.c (D.c x)) := by
      rw [D.cc]
      exact hne.symm
    have e := forward (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))) eq ne
    rw [D.cc] at e
    exact e.symm
  · exact forward hn h hne

/-- Consecutive old positions at a pole, with arbitrary orientation
of the flag selected at each end. -/
def Corner (x y : I) : Prop :=
  ∃ i j, (i = x ∨ i = D.b x) ∧ (j = y ∨ j = D.b y) ∧ D.c i = j

omit [Finite I] in
lemma Corner.symm {D : FlagMap G I} (h : D.Corner x y) : D.Corner y x := by
  obtain ⟨i, j, hi, hj, rfl⟩ := h
  exact ⟨_, _, hj, hi, D.cc _⟩

/-- Graph of consecutive old bag indices, one cycle per pole if
all flags at it are accounted for. -/
def old {U : Type*} (f : U → I) : SimpleGraph U where
  Adj u v := u ≠ v ∧ D.Corner (f u) (f v)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- On omitted edges the current matching pairs are the old side
pairs. Thus old corners still define adjacencies on the boundary. -/
theorem corner_keep (hx : D.place R x = D.place R o) (hy : D.place R y = D.place R o)
    (ex : D.edge x ∉ R) (ey : D.edge y ∉ R) (hc : D.Corner x y)
    (hne : D.slot R o x ≠ D.slot R o y) :
    (rim (D.span R o)).Adj (D.slot R o x) (D.slot R o y) := by
  have change {u v : I} (hu : D.place R u = D.place R o) (e : D.edge u ∉ R)
      (h : v = u ∨ v = D.b u) : D.place R v = D.place R o ∧ D.slot R o v = D.slot R o u := by
    rcases h with rfl | rfl
    · exact ⟨hu, rfl⟩
    · rw [← D.mate_out e]
      exact ⟨(D.place_mate _ _).trans hu, D.slot_mate hu⟩
  obtain ⟨i, j, hi, hj, eq⟩ := hc
  obtain ⟨pi, si⟩ := change hx ex hi
  obtain ⟨_, sj⟩ := change hy ey hj
  rw [← si, ← sj] at hne ⊢
  exact D.corner_adj pi eq hne

#print axioms consecutive
#print axioms corner_at
#print axioms corner_adj
#print axioms Corner.symm
#print axioms old
#print axioms corner_keep

end GNRS.Vortex.FlagMap
