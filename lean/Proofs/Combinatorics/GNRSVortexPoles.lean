import Proofs.Combinatorics.GNRSVortexShortest

/-!
# Attaching pole spokes to the geodesic forest

Adjoin one vertex of type `P` for every pole, and point every
perimeter vertex to its prescribed pole. The new graph is again
the graph of a decreasing parent map, now with precisely the poles
as fixed points. This realizes the first forest in `sub:cut` of
`Papers/gnrs-article.tex` using the disjoint sum of the ordinary
vertices and the poles.
-/

noncomputable section
open scoped Classical
namespace GNRS.Vortex.Forest
open SimpleGraph Sum

variable {V P : Type*} [Fintype V] {G F : SimpleGraph V} {Y T : Set V}
  {l : V → V → ℝ} (A : Forest G F Y T l) (π : T → P)

/-- Replace every old root loop by an actual spoke. -/
def up : Y ⊕ P → Y ⊕ P
  | inl x => if hx : (x : V) ∈ T then inr (π ⟨x, hx⟩) else inl (A.tree.parent x)
  | inr p => inr p

/-- All poles have height zero. Raise the ordinary height by one,
so even the new edges are strictly decreasing. -/
def poles : Descent (Y ⊕ P) where
  parent := A.up π
  height := Sum.elim (fun x => A.tree.height x + 1) (fun _ => 0)
  lower := by
    rintro (x | p) h
    · by_cases hx : (x : V) ∈ T
      · rw [up, dite_eq_left hx]
        change 0 < A.tree.height x + 1
        rw [A.value]
        linarith only [A.nearest.nonneg A.connected A.lengths x]
      · rw [up, dite_eq_right hx]
        have he := A.tree.lower x (fun e => hx ((A.stop x).mp e))
        exact add_lt_add_left he _
    · exact (h rfl).elim

lemma up_terminal (x : Y) (hx : (x : V) ∈ T) :
    (A.poles π).parent (inl x) = inr (π ⟨x, hx⟩) :=
  dite_eq_left hx

lemma up_ordinary (x : Y) (hx : (x : V) ∉ T) :
    (A.poles π).parent (inl x) = inl (A.tree.parent x) :=
  dite_eq_right hx

lemma up_pole (p : P) : (A.poles π).parent (inr p) = inr p := rfl

/-- On the ordinary vertices the original predecessor forest is
unchanged. -/
lemma ordinary_adj (x y : Y) :
    (A.poles π).graph.Adj (inl x) (inl y) ↔ A.tree.graph.Adj x y := by
  have step (x y : Y) (hne : x ≠ y) :
      (A.poles π).parent (inl x) = inl y ↔ A.tree.parent x = y := by
    by_cases hx : (x : V) ∈ T
    · rw [A.up_terminal π x hx, (A.stop x).mpr hx]
      simp [hne]
    · rw [A.up_ordinary π x hx]
      simp
  by_cases he : x = y
  · subst y
    simp
  · change (_ ≠ _ ∧ (_ ∨ _)) ↔ (_ ≠ _ ∧ (_ ∨ _))
    rw [step _ _ he, step _ _ (Ne.symm he)]
    simp

/-- A pole sees precisely its own terminals. -/
lemma spoke_adj (x : Y) (p : P) :
    (A.poles π).graph.Adj (inl x) (inr p) ↔ ∃ hx : (x : V) ∈ T, π ⟨x, hx⟩ = p := by
  change _ ≠ _ ∧ (_ = _ ∨ _ = _) ↔ _
  by_cases hx : (x : V) ∈ T
  · rw [A.up_terminal π x hx, A.up_pole]
    simp [hx]
  · rw [A.up_ordinary π x hx, A.up_pole]
    simp [hx]

lemma no_pole_edge (p q : P) : ¬ (A.poles π).graph.Adj (inr p) (inr q) := by
  rintro ⟨hne, h | h⟩
  · exact hne h
  · exact hne h.symm

/-- The terminal reached by the ordinary path from a vertex. -/
def endpoint (x : Y) : T := ⟨A.tree.root x, A.root_mem x⟩

variable [Finite P]

/-- Paths from ordinary vertices reach the pole assigned to the
terminal at the end of their ordinary route. -/
lemma pole_root (x : Y) :
    (A.poles π).root (inl x) = inr (π (A.endpoint x)) := by
  revert x
  apply A.tree.induction
  intro x ih
  rw [← (A.poles π).root_parent (inl x)]
  by_cases hx : (x : V) ∈ T
  · have hr := A.tree.root_self ((A.stop x).mpr hx)
    have he : A.endpoint x = ⟨x, hx⟩ := Subtype.ext (congrArg (fun y : Y => (y : V)) hr)
    rw [A.up_terminal π x hx, he]
    exact (A.poles π).root_self rfl
  · have he : A.endpoint (A.tree.parent x) = A.endpoint x :=
      Subtype.ext (congrArg (fun y : Y => (y : V)) (A.tree.root_parent x))
    rw [A.up_ordinary π x hx, ih (fun h => hx ((A.stop x).mp h)), he]

/-- There are as many components as poles, with isolated poles
allowed. -/
lemma pole_connected (x : Y) (p : P) :
    (A.poles π).graph.Reachable (inl x) (inr p) ↔ π (A.endpoint x) = p := by
  rw [(A.poles π).reachable_iff, A.pole_root, (A.poles π).root_self (A.up_pole π p)]
  simp

#print axioms poles
#print axioms up_terminal
#print axioms up_ordinary
#print axioms up_pole
#print axioms ordinary_adj
#print axioms spoke_adj
#print axioms no_pole_edge
#print axioms pole_root
#print axioms pole_connected

end GNRS.Vortex.Forest
