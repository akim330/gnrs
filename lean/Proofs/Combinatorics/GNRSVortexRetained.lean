import Proofs.Combinatorics.GNRSVortexPrune
import Proofs.Combinatorics.GNRSVortexSelection

/-!
# The retained graph on selected root paths and poles

For `sub:cut` of `Papers/gnrs-article.tex`, retain all poles and the
ordinary vertices on the selected geodesics. Pruning the rest removes
only parts of the pole forest closed away from its roots. In particular
the graph induced on the retained vertices by the chosen tree together
with the residual edges is connected, including the case of a single
isolated pole and no true vertices.
-/

noncomputable section
namespace GNRS.Vortex.Forest
open SimpleGraph Sum

variable {V P : Type*} [Fintype V] {G F : SimpleGraph V} {Y T : Set V}
  {l : V → V → ℝ} (A : Forest G F Y T l) (π : T → P) (S : Finset Y)
  (B : SimpleGraph (Y ⊕ P)) (J : Set (Sym2 (Y ⊕ P)))

/-- All poles survive, even those with no selected spoke. -/
def retained : Set (Y ⊕ P) := {v | Sum.elim (fun x : Y => (x : V) ∈ A.cut S) (fun _ => True) v}

lemma retained_base (x : Y) :
    inl x ∈ A.retained (P := P) S ↔ (x : V) ∈ A.cut S := Iff.rfl

lemma retained_pole (p : P) : inr p ∈ A.retained S := trivial

/-- A retained ordinary vertex brings its entire remaining route
with it, so the next vertex is always retained. -/
lemma cut_parent (x : Y) (hx : (x : V) ∈ A.cut S) : (A.tree.parent x : V) ∈ A.cut S := by
  apply A.closed S hx
  exact (A.support x _).mpr ⟨_, (A.tree.follows x).parent_mem (A.tree.fixed x), rfl⟩

lemma retained_parent (x : Y ⊕ P) (hx : x ∈ A.retained S) :
    (A.poles π).parent x ∈ A.retained S := by
  cases x with
  | inr p => exact A.retained_pole S p
  | inl x =>
    by_cases h : (x : V) ∈ T
    · rw [A.up_terminal π x h]
      exact A.retained_pole S _
    · rw [A.up_ordinary π x h]
      exact A.cut_parent S x hx

/-- Every selected link has both endpoints in the retained set.
Writing this for arbitrary incident vertices avoids imposing an
orientation on the links. -/
lemma retained_link {e : Sym2 (Y ⊕ P)} (he : e ∈ A.links π B J)
    {x : Y ⊕ P} (hx : x ∈ e) : x ∈ A.retained (A.keep π B J) := by
  cases x with
  | inr p => exact A.retained_pole _ _
  | inl x => exact A.starts _ ((A.mem_keep π B J x).mpr ⟨e, he, hx⟩)

/-- Every ordinary vertex has a genuine outgoing edge in the
augmented forest, either an old predecessor edge or a spoke. -/
lemma pole_moves (x : Y) : (A.poles π).parent (inl x) ≠ inl x := by
  by_cases hx : (x : V) ∈ T
  · rw [A.up_terminal π x hx]
    simp
  · rw [A.up_ordinary π x hx]
    exact fun h => hx ((A.stop x).mp (inl.inj h))

/-- The pruning conditions use no geometric assumption about the
residual edge set. -/
theorem pruned (ho : (A.poles π).graph ≤ B) :
    (A.poles π).Pruned (B ⊔ fromEdgeSet J) (A.retained (A.keep π B J)) where
  sub := ho.trans le_sup_left
  roots := by
    rintro (x | p) h
    · exact (A.pole_moves π x h).elim
    · exact A.retained_pole _ _
  up := A.retained_parent π _
  extra := by
    intro x y e h
    refine A.retained_link π B J (e := s(x, y)) ?_ (Sym2.mem_mk_left _ _)
    rcases e with e | e
    · exact .inl ⟨e, h⟩
    · exact .inr ((fromEdgeSet_adj _).mp e).1

variable [Finite P]

/-- Connectivity of the actual retained graph. -/
theorem retained_connected (ho : (A.poles π).graph ≤ B) (ht : B.IsTree) :
    ((B ⊔ fromEdgeSet J).induce (A.retained (A.keep π B J))).Connected :=
  (A.pruned π B J ho).connected (ht.connected.mono le_sup_left)

#print axioms retained_base
#print axioms retained_pole
#print axioms cut_parent
#print axioms retained_parent
#print axioms retained_link
#print axioms pole_moves
#print axioms pruned
#print axioms retained_connected

end GNRS.Vortex.Forest
