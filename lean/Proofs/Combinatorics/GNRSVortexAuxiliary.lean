import Proofs.Combinatorics.GNRSVortexPoles

/-!
# The base augmented by poles

For `sub:cut` of `Papers/gnrs-article.tex`, augment the base by one
pole for each perimeter and one spoke joining each perimeter vertex
to its pole. The graph is independent of edge lengths, and the forest
of shortest paths with all spokes is a spanning forest within it.
Only ordinary base edges can be needed to extend it to a tree.
-/

noncomputable section
namespace GNRS.Vortex
open SimpleGraph Sum

variable {V P : Type*} {F G : SimpleGraph V} {Y T : Set V} {π : T → P}

/-- A simple graph on the disjoint sum of ordinary vertices and poles.
Its ordinary part is the restriction of the base to the set `Y`. -/
def auxiliary (F : SimpleGraph V) (Y T : Set V) (π : T → P) : SimpleGraph (Y ⊕ P) where
  Adj
    | inl x, inl y => F.Adj x y
    | inl x, inr p | inr p, inl x => ∃ hx : (x : V) ∈ T, π ⟨x, hx⟩ = p
    | inr _, inr _ => False
  symm := by
    constructor
    rintro (x | p) (y | q) h
    · exact (show F.Adj x y from h).symm
    all_goals exact h
  loopless := by
    constructor
    rintro (x | p) h
    · exact (show F.Adj x x from h).ne rfl
    · exact h

lemma auxiliary_ordinary (x y : Y) :
    (auxiliary F Y T π).Adj (inl x) (inl y) ↔ F.Adj x y := Iff.rfl

lemma auxiliary_spoke (x : Y) (p : P) :
    (auxiliary F Y T π).Adj (inl x) (inr p) ↔ ∃ hx : (x : V) ∈ T, π ⟨x, hx⟩ = p :=
  Iff.rfl

namespace Forest

variable [Fintype V] {l : V → V → ℝ} (A : Forest G F Y T l) (π : T → P)

/-- The pole forest contains all spokes and uses only base edges
elsewhere. -/
theorem poles_le : (A.poles π).graph ≤ auxiliary F Y T π := by
  rintro (x | p) (y | q) e
  · exact A.base_edge ((A.ordinary_adj π x y).mp e)
  · exact (A.spoke_adj π x q).mp e
  · exact (A.spoke_adj π y p).mp e.symm
  · exact A.no_pole_edge π _ _ e

/-- Every extra edge is ordinary, so both endpoints can be used as
starting points of ambient geodesics. -/
lemma extra_ordinary {u v : Y ⊕ P} (e : (auxiliary F Y T π).Adj u v)
    (hn : ¬(A.poles π).graph.Adj u v) :
    ∃ x y : Y, u = inl x ∧ v = inl y ∧ F.Adj x y := by
  cases u with
  | inl x =>
    cases v with
    | inl y => exact ⟨x, y, rfl, rfl, e⟩
    | inr p => exact (hn ((A.spoke_adj π x p).mpr e)).elim
  | inr p =>
    cases v with
    | inl y => exact (hn ((A.spoke_adj π y p).mpr e).symm).elim
    | inr q => exact False.elim e

/-- Mathlib extends any acyclic spanning subgraph of a connected
graph to a spanning tree. -/
theorem spanning (hc : (auxiliary F Y T π).Connected) :
    ∃ B : SimpleGraph (Y ⊕ P), (A.poles π).graph ≤ B ∧ B ≤ auxiliary F Y T π ∧ B.IsTree :=
  hc.exists_isTree_le_of_le_of_isAcyclic (A.poles_le π) (A.poles π).acyclic

#print axioms auxiliary_ordinary
#print axioms auxiliary_spoke
#print axioms poles_le
#print axioms extra_ordinary
#print axioms spanning

end Forest
end GNRS.Vortex
