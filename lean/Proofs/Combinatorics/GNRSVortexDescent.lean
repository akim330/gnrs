import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Forests from a decreasing parent map

For `sub:cut` in §11 of `Papers/gnrs-article.tex`, use the same
construction before and after adding poles. The underlying graph
of a decreasing parent map has no cycle. A vertex maximizing height
on a putative cycle would have two distinct lower neighbors, although
the parent is the only possible lower neighbor. Mathlib's cycle-graph
criterion makes this argument independent of the choice of a base
point on a cycle.
-/

noncomputable section
namespace GNRS.Vortex
open SimpleGraph Finset Function

variable {W : Type*}

/-- Fixed points are roots and contribute no self-edge. -/
structure Descent (W : Type*) where
  parent : W → W
  height : W → ℝ
  lower : ∀ x, parent x ≠ x → height (parent x) < height x

namespace Descent

variable (D : Descent W) {x y : W}

/-- Forget orientation and discard the loops at the roots. -/
def graph : SimpleGraph W where
  Adj x y := x ≠ y ∧ (D.parent x = y ∨ D.parent y = x)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma step (h : D.parent x ≠ x) : D.graph.Adj x (D.parent x) :=
  ⟨h.symm, Or.inl rfl⟩

/-- A neighbor below a point must be its unique parent. -/
lemma parent_of_le (e : D.graph.Adj x y) (h : D.height y ≤ D.height x) :
    D.parent x = y := by
  rcases e.2 with he | he
  · exact he
  · have hl := D.lower y (fun h => e.ne (he.symm.trans h))
    rw [he] at hl
    exact (hl.not_ge h).elim

/-- Mathlib's `cycleGraph_degree_three_le` gives two genuinely
different neighbors even for a triangle. -/
theorem acyclic : D.graph.IsAcyclic := by
  apply isAcyclic_iff_free_cycleGraph.mpr
  rintro n hn ⟨f⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨v, _, hm⟩ := exists_max_image univ (fun i => D.height (f i)) univ_nonempty
  have hd : 1 < ((cycleGraph (m + 3)).neighborFinset v).card := by
    rw [card_neighborFinset_eq_degree, cycleGraph_degree_three_le]
    decide
  obtain ⟨a, ha, b, hb, hne⟩ := one_lt_card.mp hd
  have he₁ := D.parent_of_le (f.toHom.map_rel' ((mem_neighborFinset _ _ _).mp ha))
    (hm a (mem_univ _))
  have he₂ := D.parent_of_le (f.toHom.map_rel' ((mem_neighborFinset _ _ _).mp hb))
    (hm b (mem_univ _))
  exact hne (f.injective (he₁.symm.trans he₂))

variable [Finite W]

/-- Induction starting at the roots. If there were an exception, one
of minimum height would contradict the predecessor step. -/
theorem induction (P : W → Prop) (step : ∀ x, (D.parent x ≠ x → P (D.parent x)) → P x) :
    ∀ x, P x := by
  by_contra! bad
  obtain ⟨x, hx, hm⟩ := Set.exists_min_image {x | ¬ P x} D.height (Set.toFinite _) bad
  apply hx
  apply step
  intro he
  by_contra hn
  exact (D.lower x he).not_ge (hm _ hn)

/-- A finite decreasing orbit eventually reaches a fixed point. -/
theorem terminates (x : W) :
    ∃ r, D.parent r = r ∧ ∃ n : ℕ, D.parent^[n] x = r := by
  revert x
  apply D.induction
  intro x ih
  by_cases he : D.parent x = x
  · exact ⟨x, he, 0, rfl⟩
  obtain ⟨r, hr, n, hn⟩ := ih he
  exact ⟨r, hr, n + 1, (iterate_succ_apply D.parent n x).trans hn⟩

/-- The fixed point reached by a vertex. -/
def root (x : W) : W := (D.terminates x).choose

lemma fixed (x : W) : D.parent (D.root x) = D.root x :=
  (D.terminates x).choose_spec.1

lemma orbit (x : W) : ∃ n : ℕ, D.parent^[n] x = D.root x :=
  (D.terminates x).choose_spec.2

/-- Compare two candidate fixed points after the sum of their two
arrival times. -/
lemma root_eq (hr : D.parent y = y) (hit : ∃ n : ℕ, D.parent^[n] x = y) : D.root x = y := by
  obtain ⟨n, hn⟩ := D.orbit x
  obtain ⟨m, hm⟩ := hit
  have h : D.parent^[m+n] x = D.root x := by
    rw [iterate_add_apply, hn, iterate_fixed (D.fixed x)]
  rw [← h, add_comm, iterate_add_apply, hm, iterate_fixed hr]

lemma root_self (he : D.parent x = x) : D.root x = x := D.root_eq he ⟨0, rfl⟩

lemma root_parent (x : W) : D.root (D.parent x) = D.root x := by
  obtain ⟨n, hn⟩ := D.orbit x
  refine D.root_eq (D.fixed x) ⟨n, ?_⟩
  rw [← iterate_succ_apply, iterate_succ_apply', hn, D.fixed]

lemma root_adj (e : D.graph.Adj x y) : D.root x = D.root y := by
  rcases e.2 with h | h
  · rw [← h, D.root_parent]
  · rw [← h, D.root_parent]

/-- No walk can connect distinct roots. -/
lemma root_walk (p : D.graph.Walk x y) : D.root x = D.root y := by
  induction p with
  | nil => rfl
  | cons e _ ih => exact (D.root_adj e).trans ih

#print axioms graph
#print axioms step
#print axioms parent_of_le
#print axioms acyclic
#print axioms induction
#print axioms terminates
#print axioms fixed
#print axioms orbit
#print axioms root_eq
#print axioms root_self
#print axioms root_parent
#print axioms root_adj
#print axioms root_walk

end Descent
end GNRS.Vortex
