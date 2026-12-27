import Proofs.Combinatorics.GNRSStripLabel

/-!
# Positioning four guard columns at each end

The two cut columns may be chosen freely in the middle after
leaving four central columns at each end. The two additional
first-buffer columns carry the marks bracketed by the guards.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Set List

variable {V : Type*} {G : SimpleGraph V} {S R : Set V} {p w h k n : ℕ}
    {M : Belt G S p w h k} {a b : ℕ} {i : Fin n} {U : Blocks w n}

structure Position (U : Blocks w n) (i : Fin n) (a b : ℕ) : Prop where
  left : U.left i + 4 ≤ a
  ordered : a < b
  right : b + 4 ≤ U.right i

namespace Blocks

def post (U : Blocks w n) (i : Fin n) (j : Bool × Fin 4) :=
  if j.1 then U.right i - j.2.val else U.left i + j.2.val

end Blocks

namespace Position
variable (z : Position U i a b)
include z

lemma limits : 2 ≤ U.left i ∧ U.left i + 4 ≤ a ∧ a < b ∧
    b + 4 ≤ U.right i ∧ U.right i + 2 < w :=
  ⟨U.start i,z.left,z.ordered,z.right,U.stop i⟩

lemma rights (j : Fin 4) :
    b < U.post i (true,j) ∧ U.post i (true,j) < U.right i+1 := by
  have := z.limits
  simp [Blocks.post]
  omega

lemma lefts (j : Fin 4) :
    U.left i-1 < U.post i (false,j) ∧ U.post i (false,j) < a := by
  have := z.limits
  simp [Blocks.post]
  omega

lemma post_bound (j : Bool × Fin 4) :
    U.left i ≤ U.post i j ∧ U.post i j ≤ U.right i ∧ U.post i j < w ∧
    U.post i j ≠ a ∧ U.post i j ≠ b := by
  have := z.limits
  unfold Blocks.post
  split <;> omega

lemma post_ne (s : Bool) (j l : Fin 4) (ne : j ≠ l) : U.post i (s,j) ≠ U.post i (s,l) := by
  have := z.limits
  cases s <;> simp only [Blocks.post,Bool.false_eq_true,ite_false,ite_true] <;> omega

lemma label (m : Marks M R) :
    ∃ d, Label m (U.left i-1) a b (U.right i+1) d := by
  have := z.limits
  exact m.label (by omega) (by omega) (by omega) (by omega)

end Position

namespace Belt
variable (M : Belt G S p w h k) (U : Blocks w n) (i : Fin n)

/-- Every first-buffer column belongs in full to the marked area. -/
lemma in_marked {j : ℕ} (l : U.left i-1 ≤ j) (r : j ≤ U.right i+1) :
    M.cell j k ⊆ M.markedArea U i :=
  subset_inter (M.inside (by have := U.stop i; omega)) (M.cells U l r)
end Belt

namespace Marks
variable (m : Marks M R)

def guards (U : Blocks w n) (i : Fin n) (j : Bool × Fin 4) := nodes (m.bar (U.post i j))

lemma guard_bound (z : Position U i a b) (j : Bool × Fin 4) :
    m.guards U i j ⊆ M.markedArea U i := by
  obtain ⟨l,r,t,_⟩ := z.post_bound j
  exact (m.sub t).trans (M.in_marked U i (by omega) (by omega))

lemma guard_separate (z : Position U i a b) (s : Bool) (j l : Fin 4) (ne : j ≠ l) :
    Disjoint (m.guards U i (s,j)) (m.guards U i (s,l)) :=
  m.bar_dis (z.post_bound _).2.2.1 (z.post_bound _).2.2.1 (z.post_ne s j l ne)

lemma guard_off (z : Position U i a b) (s : Bool) (j : Fin 4) :
    Disjoint (m.guards U i (s,j)) (M.fringe U i s) := by
  obtain ⟨l,r,t,_⟩ := z.post_bound (s,j)
  have := z.limits
  exact (cell_off (M := M) t (Belt.fringe_valid U i s)
    (by split <;> omega)).mono_left (m.sub t)

end Marks

#print axioms Position
#print axioms Blocks.post
#print axioms Position.limits
#print axioms Position.lefts
#print axioms Position.rights
#print axioms Position.post_bound
#print axioms Position.post_ne
#print axioms Position.label
#print axioms Belt.in_marked
#print axioms Marks.guards
#print axioms Marks.guard_bound
#print axioms Marks.guard_separate
#print axioms Marks.guard_off
end GNRS.Strip
