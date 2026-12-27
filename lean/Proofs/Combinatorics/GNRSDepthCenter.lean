import Proofs.Combinatorics.GNRSDepthCellular

/-!
# A central cellular piece from bounded-depth vortices

Choose minimum nested separations at the prefix cuts of each cell.
Retain the perimeter and separator vertices, and complete the
trimmed panels. Each removed component sees either a single panel
or at most three ordinary vertices. The apex set may contribute to
both kinds of adhesion. The capped graph preserves its genus and
pole bounds, and the connected panel construction costs one extra
site per vortex bag.

All depth and edge-cover hypotheses refer to the original graph or
the given cell graphs. Only the central piece uses completed edges.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

variable {G : SimpleGraph V} {a g p k : ℕ}


namespace Patch
variable {P : Patch G a g p k} {i j : Fin P.q} {x y : V}


namespace Trim
variable (U : Trim P)


open Structure

theorem all_base (hq : P.q = 0) : U.main ⊆ P.Y := by
  rintro x (h | ⟨i,_⟩)
  · exact h
  exact (Nat.not_lt_zero _ (i.isLt.trans_eq hq)).elim

/-- When no pole is present, the given auxiliary graph is already
a cellular host for the entire ordinary graph. -/
theorem no_poles [Finite V] (hq : P.q = 0) :
    Completed g p (2*(k-1)+2) U.host := by
  let f (x : U.main) : P.Y ⊕ Fin P.q := .inl ⟨x,U.all_base hq x.property⟩
  have h : Completed g p (2*(k-1)+2) (auxiliary P.F P.Y P.T P.π) :=
    Plain.cellular P.D P.connected P.genus_le P.euler (by omega)
  refine h.subgraph f ?_ ?_
  · intro x y e
    exact Subtype.ext (congrArg (fun u : P.Y => u.val) (Sum.inl.inj e))
  intro x y e
  rcases e.2 with base | ⟨i,_⟩
  · exact base.1
  exact (Nat.not_lt_zero _ (i.isLt.trans_eq hq)).elim

theorem completed [Finite V] : Completed g p (2*(k-1)+2) U.host := by
  rcases Nat.eq_zero_or_pos P.q with hq | hq
  · exact U.no_poles hq
  exact Plain.completed_of_core ⟨U.core hq⟩

/-- Restoring all edges at the apices has no effect after deletion. -/
theorem admissible [Finite V] : Admissible a g p (2*(k-1)+2) U.center U.graph := by
  let f (x : ↥(U.center \ P.Z)) : U.main := ⟨x,x.property.1.resolve_right x.property.2⟩
  refine ⟨P.Z,P.apices,U.completed.subgraph f ?_ ?_⟩
  · exact fun _ _ e => Subtype.ext (congrArg (fun u : U.main => u.val) e)
  intro x y e
  exact e.2.resolve_right (not_or.mpr ⟨x.property.2,y.property.2⟩)

#print axioms all_base
#print axioms no_poles
#print axioms completed
#print axioms admissible

end Trim

open Structure

/-- Cellular assembly with a uniform adhesion bound and the location
of every outside component. Both the base and the apices stay in the
central bag, including all ordinary vertices of any designated wall. -/
theorem center [Fintype V] (P : Patch G a g p k) :
    ∃ (B : Set V) (H : SimpleGraph V), P.Y ∪ P.Z ⊆ B ∧
      Admissible a g p (2*(k-1)+2) B H ∧
      (∀ x ∈ B, ∀ y ∈ B, G.Adj x y → H.Adj x y) ∧
      ∀ C, Flap G Set.univ B C → H.IsClique (rim G B C) ∧
        (rim G B C).ncard ≤ a + max 3 (2*(k-1)+1) ∧
        (Flap G Set.univ (unionCells P.Y P.cell ∪ P.Z) C ∨ ∃ i, C ⊆ P.cell i \ P.Y) := by
  obtain ⟨U⟩ := P.trim
  exact ⟨U.center,U.graph,U.retained,U.admissible,U.covers,U.flaps⟩

#print axioms center

end Patch
end GNRS.Depth
