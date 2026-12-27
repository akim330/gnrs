import Proofs.Combinatorics.GNRSTilesReturn

/-!
# Ordinary cell arrays after returning the rings

The old indices and graphs are unchanged. At each new index
the cell and its graph pick up exactly the matching ring.
-/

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
variable {r l₀ : Fin n → List V} {I : Set (Fin q)}
  {Y : Fin n → Set V} {H : Fin n → SimpleGraph V}
open Depth.Surface.System
variable {D : Surface S (Set.range (revise I f r)) m}
  {B : Surface T (Set.range (revise I f l₀)) m}
  {block : Fin n → Set V} {fresh : Fin n → SimpleGraph V}

namespace Retreat

theorem revised_cells :
    cells (incoming I n) (padded I Y) (revise I cell block) =
      revise I cell (fun j => block j ∪ Y j) := by
  funext k
  obtain ⟨i|i,rfl⟩ := (index I n).surjective k
  · rw [cells,ite_eq_right (unused i),Surface.System.old,Surface.System.old]
  change cells _ _ _ (placed I i) = revise _ _ _ (placed I i)
  rw [cells,ite_eq_left (used i),value,entry,value]

theorem revised_graphs :
    graphs (incoming I n) (padded I H) (revise I cell block) (revise I net fresh) =
      revise I net (fun j => internal (fresh j) (block j) ⊔ H j) := by
  funext k
  obtain ⟨i|i,rfl⟩ := (index I n).surjective k
  · rw [graphs,ite_eq_right (unused i),Surface.System.old,Surface.System.old]
  change graphs _ _ _ _ (placed I i) = revise _ _ _ (placed I i)
  rw [graphs,ite_eq_left (used i),value,value,entry,value]

variable (w : Retreat D B (incoming I n) (padded I Y) (padded I H))
  (sys : Surface.System G Z B (revise I cell block) (revise I net fresh))
include w sys

theorem revised_meet (j : Fin n) : block j ∩ Y j = nodes (l₀ j) := by
  have h := w.common sys (used (I := I) j)
  rwa [value,entry,value] at h

#print axioms revised_cells
#print axioms revised_graphs
#print axioms revised_meet

end Retreat
end GNRS.Tiles
