import Proofs.Combinatorics.GNRSVortexRoutes

/-!
# Connectivity under pruning a forest

Let a finite graph contain the forest of a decreasing parent map.
Keep a parent-closed set containing every root and both endpoints of
every extra edge. The induced graph on this set remains connected if
the original graph was connected. For the proof, replace each vertex
on a walk by its root. A forest step now has equal images, and any
extra step can be lifted through the two retained routes.
-/

noncomputable section
namespace GNRS.Vortex.Descent
open SimpleGraph

variable {W : Type*} {D : Descent W} {B : SimpleGraph W} {R : Set W}

/-- The first step of a nontrivial oriented path carries the start
to its parent. This includes a zero-length route at a root. -/
lemma Follows.parent_mem {x y : W} {p : D.graph.Walk x y} (hp : D.Follows p)
    (hy : D.parent y = y) : D.parent x ∈ p.support := by
  cases p with
  | nil => simp [hy]
  | cons e p =>
    rw [((follows_cons _ _).mp hp).1, Walk.support_cons]
    exact List.mem_cons.mpr (.inr p.start_mem_support)

/-- Exact closure conditions on a set of vertices to retain. -/
structure Pruned (D : Descent W) (B : SimpleGraph W) (R : Set W) : Prop where
  sub : D.graph ≤ B
  roots : ∀ x, D.parent x = x → x ∈ R
  up : ∀ x ∈ R, D.parent x ∈ R
  extra : ∀ x y, B.Adj x y → ¬D.graph.Adj x y → x ∈ R

namespace Pruned

variable [Finite W] (h : D.Pruned B R)

/-- Each vertex is represented by its root in the retained set. -/
def rep (x : W) : R := ⟨D.root x, h.roots _ (D.fixed x)⟩

lemma rep_parent (x : W) : h.rep (D.parent x) = h.rep x :=
  Subtype.ext (D.root_parent x)

/-- The full route from each retained vertex to its root stays in
the retained graph. In this lemma, only reachability is needed. -/
lemma to_root (x : W) (hx : x ∈ R) :
    (B.induce R).Reachable (⟨x, hx⟩ : R) (h.rep x) := by
  revert x
  apply D.induction
  intro x ih hx
  by_cases he : D.parent x = x
  · rw [show h.rep x = (⟨x, hx⟩ : R) from Subtype.ext (D.root_self he)]
  · rw [← h.rep_parent x]
    have e : (B.induce R).Adj (⟨x, hx⟩ : R) (⟨D.parent x, h.up x hx⟩ : R) := h.sub (D.step he)
    exact e.reachable.trans (ih he (h.up x hx))

/-- Roots of adjacent vertices are joined in the retained graph,
even if one of the two starting vertices has been pruned. -/
lemma step {x y : W} (e : B.Adj x y) : (B.induce R).Reachable (h.rep x) (h.rep y) := by
  by_cases hf : D.graph.Adj x y
  · rw [show h.rep x = h.rep y from Subtype.ext (D.root_adj hf)]
  have hx := h.extra x y e hf
  have hy := h.extra y x e.symm (fun ha => hf ha.symm)
  have ej : (B.induce R).Adj (⟨x, hx⟩ : R) (⟨y, hy⟩ : R) := e
  exact (h.to_root x hx).symm.trans (ej.reachable.trans (h.to_root y hy))

lemma walk {x y : W} (p : B.Walk x y) : (B.induce R).Reachable (h.rep x) (h.rep y) := by
  induction p with
  | nil => exact .rfl
  | cons e _ ih => exact (h.step e).trans ih

include h in
theorem connected (hc : B.Connected) : (B.induce R).Connected := by
  have : Nonempty R := hc.nonempty.map h.rep
  refine ⟨?_⟩
  intro x y
  obtain ⟨p⟩ := hc x y
  exact (h.to_root x x.property).trans ((h.walk p).trans (h.to_root y y.property).symm)

#print axioms Follows.parent_mem
#print axioms rep_parent
#print axioms to_root
#print axioms step
#print axioms walk
#print axioms connected

end Pruned
end GNRS.Vortex.Descent
