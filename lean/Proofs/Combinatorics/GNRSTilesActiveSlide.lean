module

public import Proofs.Combinatorics.GNRSTilesActiveCuts

/-!
# Absorbing any intermediate layer at an active index

Move from the bare rim to the chosen circuit. The active graph
becomes the actual halo residual, with no further edge restrictions.
Neither the covered labels nor the support bound change.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner

universe u
variable {V : Type u} {G P E : SimpleGraph V} {L M N : List V}
  {S T Z K R C : Set V} {n d i j t : ℕ} {U : Channel P n d}
open Function
variable {q m : ℕ} {k l : Fin q} {f : Fin q → List V}
  {cell : Fin q → Set V} {net : Fin q → SimpleGraph V}
  {A : Surface S (Set.range f) m}

variable [Fintype V]
namespace Active
variable (a : Active (net k) (cell k) Z (f k) n d) {D : Rotation a.P}
  (b : a.Cuts D) (h : Halo (internal (net k) (cell k)) Z a.K (nodes a.L)
    D (a.U.wheel i).rim)

/-- Slide exactly one index, retaining every other graph and rim. -/
theorem slide (b : a.Cuts D) (hi : 0 < i) (id : i < d)
    (sys : Surface.System G Z A cell net) (ok : Faithful G Z cell net) (no : NoBiclique G Z t)
    (sup : Supported G (unionCells S cell ∪ Z)) :
    ∃ B : Surface (S ∪ h.core) (Set.range (update f k (a.U.wheel i).rim)) m,
      Surface.System G Z B (update cell k (cell k ∩ h.society)) (update net k h.rest) ∧ Faithful G Z (update cell k (cell k ∩ h.society)) (update net k h.rest) ∧ NoBiclique G Z t ∧
      Supported G (unionCells (S ∪ h.core) (update cell k (cell k ∩ h.society)) ∪ Z) ∧
      ∀ x y, B.Edge x y ↔ A.Edge x y ∨ (h.sheet a.robust).graph.Adj x y := by
  have w := Active.collar h b hi id (ok.narrow k)
  obtain ⟨B,s,r,u,edges⟩ := sys.slide_live w ok no (fun _ _ _ _ e => (Active.rest_le h e).1)
  refine ⟨B,s,r,u,?_,edges⟩
  rwa [w.area]
end Active
end GNRS.Tiles
