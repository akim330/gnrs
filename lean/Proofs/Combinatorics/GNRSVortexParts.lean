import Proofs.Combinatorics.GNRSVortexAuxiliary

/-!
# Connectivity after replacing the vortices by spokes

In `sub:cut` of `Papers/gnrs-article.tex` a vortex interior is
represented by its pole. Its perimeter vertices stay on the base.
For all edges internal to that vortex, the images of their endpoints
are joined by at most two spokes. Thus connectivity is preserved even
when the original base is disconnected.
-/

noncomputable section
open scoped Classical
namespace GNRS.Vortex
open SimpleGraph Sum Problem

variable {V P : Type*} {G F : SimpleGraph V} {Y T : Set V} {π : T → P}

/-- Incidences needed from a decomposition into a base and vortices.
The value of `home` at a nonterminal base vertex is immaterial.
An edge is allowed to belong both to the base and to a vortex. -/
structure Parts (G F : SimpleGraph V) (Y T : Set V) (π : T → P) where
  sub : F ≤ G
  inside : T ⊆ Y
  used : Function.Surjective π
  home : V → P
  agrees : ∀ t : T, home t = π t
  edge : ∀ x y, G.Adj x y → (x ∈ Y ∧ y ∈ Y ∧ F.Adj x y) ∨
    (home x = home y ∧ (x ∈ Y → x ∈ T) ∧ (y ∈ Y → y ∈ T))

namespace Parts
variable (D : Parts G F Y T π)

/-- Route each nonbase vertex to its pole, and fix the base. -/
def project (x : V) : Y ⊕ P := if h : x ∈ Y then inl ⟨x, h⟩ else inr (D.home x)

lemma project_base (x : Y) : D.project x = inl x := dite_eq_left x.property

include D in
/-- Each formal pole has a spoke since empty perimeters have been
discarded. This also excludes the empty terminal set on a connected
host with at least one vertex. -/
lemma nonempty (gc : G.Connected) : T.Nonempty := by
  obtain ⟨x⟩ := gc.nonempty
  obtain ⟨t, _⟩ := D.used (D.home x)
  exact ⟨t, t.property⟩

include D in
lemma before : Before G F Y T := by
  intro x hx hn y e
  rcases D.edge x y e with h | h
  · exact h.2
  · exact (hn (h.2.1 hx)).elim

/-- From the image of a vertex in a vortex one needs either one
spoke or no edges to reach its pole. -/
lemma to_pole {x : V} (h : x ∈ Y → x ∈ T) :
    (auxiliary F Y T π).Reachable (D.project x) (inr (D.home x)) := by
  unfold project
  split
  · rename_i hx
    exact (Adj.reachable ((auxiliary_spoke _ _).mpr ⟨h hx, (D.agrees ⟨x, h hx⟩).symm⟩))
  · exact .rfl

lemma project_edge {x y : V} (e : G.Adj x y) :
    (auxiliary F Y T π).Reachable (D.project x) (D.project y) := by
  rcases D.edge x y e with ⟨hx, hy, e⟩ | ⟨eq, hx, hy⟩
  · rw [D.project_base ⟨x, hx⟩, D.project_base ⟨y, hy⟩]
    exact Adj.reachable e
  · have h := D.to_pole hx
    rw [eq] at h
    exact h.trans (D.to_pole hy).symm

lemma project_walk {x y : V} (w : G.Walk x y) :
    (auxiliary F Y T π).Reachable (D.project x) (D.project y) := by
  induction w with
  | nil => exact .rfl
  | cons e _ ih => exact (D.project_edge e).trans ih

include D in
/-- Every auxiliary vertex is either in the image of the host, or
a pole adjacent to a terminal in the image. -/
theorem connected (gc : G.Connected) : (auxiliary F Y T π).Connected := by
  obtain ⟨v⟩ := gc.nonempty
  have h (x : V) : (auxiliary F Y T π).Reachable (D.project v) (D.project x) := by
    obtain ⟨w⟩ := gc v x
    exact D.project_walk w
  refine (connected_iff_exists_forall_reachable _).mpr ⟨D.project v, ?_⟩
  rintro (x | p)
  · exact (D.project_base x) ▸ h x
  · obtain ⟨t, rfl⟩ := D.used p
    have hr := h t
    rw [D.project_base ⟨t, D.inside t.property⟩] at hr
    exact hr.trans (Adj.reachable ((auxiliary_spoke _ _).mpr ⟨t.property, rfl⟩))

include D in
/-- Construct the forest and a spanning tree simultaneously from
a weighted host with the stated incidence data. -/
theorem tree [Fintype V] (gc : G.Connected) {l : V → V → ℝ} (hl : Lengths G l) :
    ∃ (A : Forest G F Y T l) (B : SimpleGraph (Y ⊕ P)),
      (A.poles π).graph ≤ B ∧ B ≤ auxiliary F Y T π ∧ B.IsTree := by
  obtain ⟨A⟩ := Forest.exists_forest gc hl D.sub D.inside (D.nonempty gc) D.before
  exact ⟨A, A.spanning π (D.connected gc)⟩

#print axioms project_base
#print axioms nonempty
#print axioms before
#print axioms to_pole
#print axioms project_edge
#print axioms project_walk
#print axioms connected
#print axioms tree

end Parts
end GNRS.Vortex
