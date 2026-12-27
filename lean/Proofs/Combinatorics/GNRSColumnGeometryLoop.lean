import Proofs.Combinatorics.GNRSColumnGeometryLeafOrder

/-!
# Fundamental cycles as pairs of column paths

Follow the predecessor tree from the root to one arm, then leave the
tree along that arm. The flow has excess one at the root. Subtract
the analogous flow on the paired arm. The terminal terms give the
opposite incidences of one non-tree edge, forming a circulation.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root
open SimpleGraph Spin

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  (R : Root G l o) {x y : V} {a : R.Index}

/-- Flow from the parent into x on the way to the specified column.
The root has no incoming edge. -/
def incoming (a : R.Index) (x y : V) : ℤ :=
  if x ≠ o ∧ R.Ancestor x (R.base a) then pulse (R.parent x) y else 0

/-- Flow directed away from x, including the last outward port. -/
def outgoing (a : R.Index) (x y : V) : ℤ :=
  if R.Ancestor x (R.base a) then pulse (R.port x a) y else 0

/-- Every outgoing incidence is either an incoming incidence at
a child or the terminal incidence of this very leaf. -/
lemma flow_step (a : R.Index) (x y : V) :
    R.outgoing a x y = R.incoming a y x + pulse (R.base a) x * pulse (R.base (R.mate a)) y := by
  by_cases hx : x = R.base a
  · subst x
    have zero : R.incoming a y (R.base a) = 0 := by
      unfold incoming
      split
      · rename_i h
        have ne : R.base a ≠ R.parent y := by
          intro eq
          have lt := R.decreases h.1
          rw [← eq] at lt
          exact lt.not_ge (R.ancestor_height h.2)
        exact ite_eq_right ne
      · rfl
    simp [outgoing,R.refl,R.port_base,zero,pulse]
  have stop : pulse (R.base a) x = 0 := ite_eq_right hx
  rw [stop, zero_mul, add_zero]
  by_cases hy : y ≠ o ∧ R.Ancestor y (R.base a) ∧ R.parent y = x
  · have ha : R.Ancestor x (R.base a) := hy.2.2 ▸ R.trans (R.parent_ancestor y) hy.2.1
    simp [outgoing, incoming, R.port_eq hy.1 hy.2.2 hy.2.1, ha, hy.1, hy.2.1, pulse, hy.2.2]
  have zero : R.incoming a y x = 0 := by
    unfold incoming
    split
    · rename_i h
      exact ite_eq_right fun e => hy ⟨h.1,h.2,e.symm⟩
    · rfl
  rw [zero]
  unfold outgoing
  split
  · rename_i h
    obtain ⟨no,pz,anc⟩ := R.port_child h hx
    unfold pulse
    split
    · rename_i e
      subst y
      exact (hy ⟨no,anc,pz⟩).elim
    · rfl
  · rfl

/-- Signed flow from the root towards one terminal incidence. -/
def turn (a : R.Index) (x y : V) := R.outgoing a x y - R.incoming a x y

lemma turn_balance (a : R.Index) (x : V) :
    ∑ y, R.turn a x y = if x = o then 1 else 0 := by
  unfold turn
  rw [Finset.sum_sub_distrib]
  by_cases h : x = o
  · subst x
    simp [outgoing, incoming, R.reaches_root]
  by_cases anc : R.Ancestor x (R.base a) <;> simp [outgoing,incoming,h,anc]

lemma turn_support (ha : a ≠ R.mate a) (off : ¬ G.Adj x y) : R.turn a x y = 0 := by
  have out : R.outgoing a x y = 0 := by
    unfold outgoing
    split
    · rename_i h
      exact ite_eq_right fun (e : y = R.port x a) => off (e.symm ▸ (R.port_edge h ha).1)
    · rfl
  have inn : R.incoming a x y = 0 := by
    unfold incoming
    split
    · rename_i h
      exact ite_eq_right fun (e : y = R.parent x) => off (e.symm ▸ (R.step _ h.1).1)
    · rfl
  rw [turn,out,inn,sub_zero]

/-- The oriented fundamental cycle associated to a paired tip. -/
def cycleFlow (a : R.Index) (x y : V) := R.turn a x y - R.turn (R.mate a) x y

omit [Fintype V] in
lemma mate_ne (ha : a ≠ R.mate a) : R.mate a ≠ R.mate (R.mate a) := by
  rw [R.mate_mate]
  exact ha.symm

theorem cycle_flow (ha : a ≠ R.mate a) : Circulation G (R.cycleFlow a) := by
  constructor
  · intro x y
    simp only [cycleFlow,turn,flow_step,R.mate_mate]
    ring
  · intro x y off
    rw [cycleFlow,R.turn_support ha off,R.turn_support (R.mate_ne ha) off,sub_zero]
  · intro x
    unfold cycleFlow
    rw [Finset.sum_sub_distrib,R.turn_balance,R.turn_balance,sub_self]

#print axioms flow_step
#print axioms turn_balance
#print axioms turn_support
#print axioms mate_ne
#print axioms cycle_flow

end GNRS.Column.Root
