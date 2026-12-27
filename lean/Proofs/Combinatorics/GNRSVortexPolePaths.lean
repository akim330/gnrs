import Proofs.Combinatorics.GNRSVortexRetained

/-!
# Pole paths and the edges that survive pruning

The path from each ordinary start in the enlarged forest is exactly
its old path followed by its final spoke. On restriction to the
retained vertices the edges of the forest are precisely the union
of the selected paths. This identifies the graph used in `sub:cut`
of `Papers/gnrs-article.tex` without selecting further walks.
-/

noncomputable section
namespace GNRS.Vortex
open SimpleGraph Sum

namespace Descent

variable {W : Type*} {D : Descent W} {x y : W}

/-- At a nonroot the edge to the parent occurs on every oriented
route ending at a root. -/
lemma Follows.parent_edge {p : D.graph.Walk x y} (hp : D.Follows p)
    (hy : D.parent y = y) (hx : D.parent x ≠ x) : s(x, D.parent x) ∈ p.edges := by
  cases p with
  | nil => exact (hx hy).elim
  | cons e p =>
    rw [((follows_cons _ _).mp hp).1, Walk.edges_cons]
    exact List.mem_cons.mpr (.inl rfl)

/-- Uniqueness of a simple path in a forest also applies when its
endpoints are only propositionally equal. -/
lemma same_support {z : W} {p : D.graph.Walk x y} {q : D.graph.Walk x z}
    (hp : p.IsPath) (hq : q.IsPath) (he : y = z) : p.support = q.support := by
  subst z
  have e : (⟨p, hp⟩ : D.graph.Path x y) = ⟨q, hq⟩ :=
    (D.acyclic.subsingleton_path x y).elim _ _
  exact congrArg (fun z : D.graph.Path x y => z.val.support) e

end Descent

namespace Forest

variable {V P : Type*} [Fintype V] {G F : SimpleGraph V} {Y T : Set V}
  {l : V → V → ℝ} (A : Forest G F Y T l) (π : T → P) (S : Finset Y)

/-- Inclusion of the ordinary forest in its pole extension. -/
def enter : A.tree.graph →g (A.poles π).graph :=
  ⟨inl, fun {_ _} h => (A.ordinary_adj π _ _).mpr h⟩

/-- Follow the ordinary path and then the designated spoke. -/
def toPole (x : Y) :
    (A.poles π).graph.Walk (inl x) (inr (π (A.endpoint x))) :=
  ((A.tree.route x).map (A.enter π)).concat
    ((A.spoke_adj π _ _).mpr ⟨A.root_mem x, rfl⟩)

lemma toPole_support (x : Y) :
    (A.toPole π x).support =
      (A.tree.route x).support.map inl ++ [inr (π (A.endpoint x))] := by
  unfold toPole
  erw [Walk.support_concat, Walk.support_map]
  rfl

lemma toPole_simple (x : Y) : (A.toPole π x).IsPath := by
  unfold toPole
  apply (Walk.isPath_concat _).mpr
  refine ⟨(A.tree.follows x).isPath.map Sum.inl_injective, ?_⟩
  erw [Walk.support_map]
  change inr _ ∉ List.map inl _
  simp

variable [Finite P]

/-- The canonical path chosen by descent through the augmented
forest is the one above. -/
theorem pole_support (x : Y) :
    ((A.poles π).route (inl x)).support =
      (A.tree.route x).support.map inl ++ [inr (π (A.endpoint x))] :=
  (Descent.same_support ((A.poles π).follows (inl x)).isPath
    (A.toPole_simple π x) (A.pole_root π x)).trans (A.toPole_support π x)

lemma mem_pole_support (x z : Y) :
    inl z ∈ ((A.poles π).route (inl x)).support ↔ (z : V) ∈ (A.path x).support := by
  rw [A.pole_support π x, A.support]
  simp only [List.mem_append, List.mem_singleton, Sum.inl_ne_inr, or_false, List.mem_map, inl.injEq]
  exact exists_congr fun _ => and_congr_right fun _ => Subtype.ext_iff

/-- An ordinary retained vertex is exactly a vertex of a selected
pole path. -/
lemma retained_path (z : Y) :
    inl z ∈ A.retained (P := P) S ↔
      ∃ x ∈ S, inl z ∈ ((A.poles π).route (inl x)).support := by
  simp only [A.retained_base, A.mem_pole_support]
  exact Iff.rfl

/-- Any retained nonroot contributes its outgoing forest edge to
some selected pole path. -/
lemma retained_parent_edge {u : Y ⊕ P} (hu : u ∈ A.retained S)
    (hne : (A.poles π).parent u ≠ u) :
    ∃ x ∈ S, s(u, (A.poles π).parent u) ∈ ((A.poles π).route (inl x)).edges := by
  cases u with
  | inr p => exact (hne rfl).elim
  | inl z =>
    obtain ⟨x, hx, hz⟩ := (A.retained_path π S z).mp hu
    exact ⟨x, hx, ((A.poles π).suffix hz).edges_subset
      (((A.poles π).follows _).parent_edge ((A.poles π).fixed _) hne)⟩

/-- There are no additional forest edges between retained vertices.
This identifies the induced graph with the union of the specified
paths before adjoining the connecting and residual edges. -/
theorem retained_edge {u v : Y ⊕ P} (hu : u ∈ A.retained S) (hv : v ∈ A.retained S) :
    (A.poles π).graph.Adj u v ↔
      ∃ x ∈ S, s(u, v) ∈ ((A.poles π).route (inl x)).edges := by
  constructor
  · rintro ⟨hne, he | he⟩
    · rw [← he]
      exact A.retained_parent_edge π S hu (fun h => hne (h.symm.trans he))
    · rw [Sym2.eq_swap, ← he]
      exact A.retained_parent_edge π S hv (fun h => hne (he.symm.trans h))
  · rintro ⟨x, _, h⟩
    exact ((A.poles π).route (inl x)).edges_subset_edgeSet h

#print axioms Descent.Follows.parent_edge
#print axioms Descent.same_support
#print axioms toPole_support
#print axioms toPole_simple
#print axioms pole_support
#print axioms mem_pole_support
#print axioms retained_path
#print axioms retained_parent_edge
#print axioms retained_edge

end Forest
end GNRS.Vortex
