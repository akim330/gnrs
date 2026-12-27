import Proofs.Combinatorics.GNRSVortexDescent

/-!
# Canonical oriented paths through the predecessor forest

The path from any vertex toward its root decreases at every step.
A subwalk is again oriented, and the canonical path from any of its
vertices is exactly the remaining suffix, by acyclicity. The connected
components of the undirected forest are precisely the root fibers.
-/

noncomputable section
namespace GNRS.Vortex.Descent
open SimpleGraph

variable {W : Type*} {D : Descent W} {x y z : W}

/-- Every traversed dart points toward its initial vertex's parent. -/
def Follows (D : Descent W) {x y : W} (p : D.graph.Walk x y) : Prop :=
  ∀ d ∈ p.darts, D.parent d.fst = d.snd

lemma follows_nil (D : Descent W) (x : W) : D.Follows (.nil : D.graph.Walk x x) := by
  simp [Follows]

lemma follows_cons (e : D.graph.Adj x y) (p : D.graph.Walk y z) :
    D.Follows (p.cons e) ↔ D.parent x = y ∧ D.Follows p := by
  simp [Follows, Walk.darts_cons]

lemma follows_append (p : D.graph.Walk x y) (q : D.graph.Walk y z) :
    D.Follows (p.append q) ↔ D.Follows p ∧ D.Follows q := by
  simp only [Follows, Walk.darts_append, List.mem_append, or_imp, forall_and]

namespace Follows

/-- Any consecutive segment inherits the orientation. -/
lemma segment {p : D.graph.Walk x y} (hp : D.Follows p)
    {a b : W} {q : D.graph.Walk a b} (hq : q.IsSubwalk p) : D.Follows q := by
  obtain ⟨u, v, he⟩ := hq
  rw [he] at hp
  simp only [follows_append] at hp
  tauto

/-- Every visit on an oriented walk has height at most its starting
height. This will rule out repetitions. -/
lemma height_le {p : D.graph.Walk x y} (hp : D.Follows p) (hz : z ∈ p.support) :
    D.height z ≤ D.height x := by
  induction p with
  | nil =>
    obtain rfl := List.mem_singleton.mp hz
    exact le_rfl
  | @cons a b c e p ih =>
    obtain ⟨h, hp⟩ := (follows_cons e p).mp hp
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact le_rfl
    have hl := D.lower a (fun he => e.ne (he.symm.trans h))
    rw [h] at hl
    exact (ih hp hz).trans hl.le

lemma isPath {p : D.graph.Walk x y} (hp : D.Follows p) : p.IsPath := by
  induction p with
  | nil => exact Walk.IsPath.nil
  | @cons a b c e p ih =>
    obtain ⟨h, hp⟩ := (follows_cons e p).mp hp
    apply (ih hp).cons
    intro ha
    have hl := D.lower a (fun he => e.ne (he.symm.trans h))
    rw [h] at hl
    exact hl.not_ge (hp.height_le ha)

/-- A root encountered along an oriented walk is its endpoint. -/
lemma fixed_end {p : D.graph.Walk x y} (hp : D.Follows p) (hz : z ∈ p.support)
    (he : D.parent z = z) : z = y := by
  obtain ⟨u, v, h⟩ := Walk.mem_support_iff_exists_append.mp hz
  rw [h, follows_append] at hp
  cases v with
  | nil => rfl
  | cons e p => exact (e.ne (he.symm.trans ((follows_cons e p).mp hp.2).1)).elim

end Follows

variable [Finite W] (D : Descent W)

/-- Follow the chosen predecessor at each step until the root. -/
lemma route_exists (x : W) :
    ∃ p : D.graph.Walk x (D.root x), D.Follows p := by
  revert x
  apply D.induction
  intro x ih
  by_cases he : D.parent x = x
  · rw [D.root_self he]
    exact ⟨.nil, D.follows_nil _⟩
  obtain ⟨p, hp⟩ := ih he
  rw [← D.root_parent x]
  exact ⟨p.cons (D.step he), (follows_cons _ _).mpr ⟨rfl, hp⟩⟩

def route (x : W) : D.graph.Walk x (D.root x) := (D.route_exists x).choose

lemma follows (x : W) : D.Follows (D.route x) := (D.route_exists x).choose_spec

/-- Any two vertices in the same root fiber are connected by the
two root paths. The opposite direction holds for arbitrary walks. -/
theorem reachable_iff (x y : W) : D.graph.Reachable x y ↔ D.root x = D.root y := by
  constructor
  · rintro ⟨p⟩
    exact D.root_walk p
  · intro h
    have hr := (D.route x).reachable
    rw [h] at hr
    exact hr.trans (D.route y).reachable.symm

/-- Every component contains exactly one fixed point. -/
theorem unique_root (x : W) :
    ∃! r, D.graph.Reachable x r ∧ D.parent r = r := by
  refine ⟨D.root x, ⟨(D.route x).reachable, D.fixed _⟩, ?_⟩
  intro y hy
  exact ((D.reachable_iff x y).mp hy.1 |>.trans (D.root_self hy.2)).symm

/-- If a vertex occurs on a route, its own route is a final segment.
No tie-breaking choices are made after the original parent map. -/
theorem suffix (hz : z ∈ (D.route x).support) :
    (D.route z).IsSubwalk (D.route x) := by
  obtain ⟨p, q, he⟩ := Walk.mem_support_iff_exists_append.mp hz
  have hq := D.follows x
  rw [he, follows_append] at hq
  have hr := D.root_walk p
  have heq : ∀ (w : W) (q : D.graph.Walk z w), D.Follows q → w = D.root z →
      (D.route z).IsSubwalk q := by
    rintro _ q h rfl
    have hq' := D.acyclic.subsingleton_path z (D.root z)
    have e : (⟨D.route z, (D.follows z).isPath⟩ : D.graph.Path z (D.root z)) =
        ⟨q, h.isPath⟩ := hq'.elim _ _
    rw [show D.route z = q from congrArg Subtype.val e]
  rw [he]
  exact (heq _ _ hq.2 hr).trans ⟨p, .nil, by simp⟩

#print axioms follows_nil
#print axioms follows_cons
#print axioms follows_append
#print axioms Follows.segment
#print axioms Follows.height_le
#print axioms Follows.isPath
#print axioms Follows.fixed_end
#print axioms route_exists
#print axioms follows
#print axioms reachable_iff
#print axioms unique_root
#print axioms suffix

end GNRS.Vortex.Descent
