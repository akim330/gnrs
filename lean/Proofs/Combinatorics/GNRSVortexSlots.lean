import Proofs.Combinatorics.GNRSVortexTurns

/-!
# A cyclic index for each matching pair

For a chosen boundary component and starting flag, assign each flag
on it a position in the cyclic traversal. Two flags of the component
have the same position precisely when they are equal or paired by
the edge matching. Positions off the chosen component default to zero
and are never used in the order assertions.
-/

noncomputable section
open scoped Classical
namespace GNRS.Vortex.FlagMap

variable {W I : Type*} {G : SimpleGraph W} (D : FlagMap G I)
  (R : Set (Sym2 W)) (o : I)

/-- A flag belongs to one of the pairs of the forward traversal. -/
def visited (x : I) : Prop :=
  ∃ n, x = D.visit R o n ∨ x = D.mate R (D.visit R o n)

lemma visited_mate {x : I} (h : D.visited R o x) : D.visited R o (D.mate R x) := by
  obtain ⟨n, rfl | rfl⟩ := h
  · exact ⟨n, .inr rfl⟩
  · exact ⟨n, .inl (D.mate_mate R _)⟩

variable [Finite I]

lemma visited_c {x : I} (h : D.visited R o x) : D.visited R o (D.c x) := by
  obtain ⟨n, rfl | rfl⟩ := h
  · obtain ⟨k, hk⟩ := D.visit_prev R o n
    exact ⟨k, .inr hk⟩
  · exact ⟨n+1, .inl (D.visit_succ R o n).symm⟩

variable {R o} {x y : I}

/-- Every flag on the component is reached in one orientation or
the other since the set of visited flags is closed under both moves. -/
lemma visit_all (hx : D.place R x = D.place R o) : D.visited R o x := by
  have hm (i : I) : D.visited R o (D.mate R i) = D.visited R o i := by
    apply propext
    exact ⟨fun h => D.mate_mate R i ▸ D.visited_mate R o h, D.visited_mate R o⟩
  have hc (i : I) : D.visited R o (D.c i) = D.visited R o i := by
    apply propext
    exact ⟨fun h => D.cc i ▸ D.visited_c R o h, D.visited_c R o⟩
  rw [D.place_constant (D.visited R o) hm hc hx]
  exact ⟨0, .inl rfl⟩

/-- Reduce the visit time modulo the period. -/
lemma visit_index (hx : D.place R x = D.place R o) :
    ∃ t : Fin (D.span R o + 1), x = D.visit R o t.val ∨
      x = D.mate R (D.visit R o t.val) := by
  obtain ⟨n, h⟩ := D.visit_all hx
  refine ⟨⟨n % (D.span R o + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩, ?_⟩
  simpa only [D.visit_mod] using h

/-- Position of the matching pair containing x. -/
def slot (R : Set (Sym2 W)) (o x : I) : Fin (D.span R o + 1) :=
  if h : D.place R x = D.place R o then (D.visit_index h).choose else 0

lemma slot_spec (hx : D.place R x = D.place R o) :
    x = D.visit R o (D.slot R o x).val ∨ x = D.mate R (D.visit R o (D.slot R o x).val) := by
  rw [slot, dite_eq_left hx]
  exact (D.visit_index hx).choose_spec

lemma slot_at (hx : D.place R x = D.place R o) (t : Fin (D.span R o + 1))
    (h : x = D.visit R o t.val ∨ x = D.mate R (D.visit R o t.val)) :
    D.slot R o x = t := by
  apply Fin.ext
  rcases D.slot_spec hx with e | e <;> rcases h with f | f
  · exact D.visit_inj R o (Nat.le_of_lt_succ (Fin.isLt _)) (Nat.le_of_lt_succ t.isLt)
      (e.symm.trans f)
  · exact (D.directions R o _ _ (e.symm.trans f)).elim
  · exact (D.directions R o _ _ (f.symm.trans e)).elim
  · exact D.visit_inj R o (Nat.le_of_lt_succ (Fin.isLt _)) (Nat.le_of_lt_succ t.isLt)
      ((Function.Involutive.injective (D.mate_mate R)) (e.symm.trans f))

lemma slot_visit (R : Set (Sym2 W)) (o : I) (n : ℕ) (hn : n ≤ D.span R o) :
    D.slot R o (D.visit R o n) = ⟨n, Nat.lt_succ_of_le hn⟩ :=
  D.slot_at (D.place_visit _ _ _) _ (.inl rfl)

lemma slot_mate (hx : D.place R x = D.place R o) :
    D.slot R o (D.mate R x) = D.slot R o x := by
  apply D.slot_at ((D.place_mate _ _).trans hx)
  rcases D.slot_spec hx with h | h
  · exact .inr (congrArg (D.mate R) h)
  · exact .inl ((congrArg (D.mate R) h).trans (D.mate_mate R _))

/-- Positions identify precisely the flags of each matching pair
on the chosen component. -/
theorem slot_eq (hx : D.place R x = D.place R o) (hy : D.place R y = D.place R o) :
    D.slot R o x = D.slot R o y ↔ x = y ∨ x = D.mate R y := by
  constructor
  · intro e
    have h := D.slot_spec hx
    rw [e] at h
    rcases h with h | h <;> rcases D.slot_spec hy with k | k
    · exact .inl (h.trans k.symm)
    · exact .inr (h.trans ((D.mate_mate R _).symm.trans (congrArg (D.mate R) k.symm)))
    · exact .inr (h.trans (congrArg (D.mate R) k.symm))
    · exact .inl (h.trans k.symm)
  · rintro (rfl | rfl)
    · rfl
    · exact D.slot_mate hy

#print axioms visited_mate
#print axioms visited_c
#print axioms visit_all
#print axioms visit_index
#print axioms slot_spec
#print axioms slot_at
#print axioms slot_visit
#print axioms slot_mate
#print axioms slot_eq

end GNRS.Vortex.FlagMap
