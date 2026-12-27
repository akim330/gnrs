import Proofs.Combinatorics.GNRSFinishStage
import Proofs.Combinatorics.GNRSStructureActive
import Proofs.Combinatorics.GNRSMetricTheorem

/-!
# From surgeries to the structure theorem

The compressed wall gives a first system with one active cell on a
disk. Its weight is the weight of the largest triple. If surgeries
always lower the weight, the whole decomposition theorem follows at the
given clique order, with constants chosen before the graph.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend

universe u v

/-- The structure theorem at one order of the excluded clique. -/
theorem Advances.structureAt {c : Bounds} {t : ℕ} (h : Advances.{u} c t) (v : c.Valid t) :
    Problem.StructureAt.{u} t := by
  obtain ⟨N,D,K,α,hK,done⟩ := h.finish c.top
  apply Structure.of_active (a := Layout.exceptions t + α) (g := 2*c.top) (p := 1+c.top)
    (k := K) (N := N) (d := D) (Nat.le_add_right _ _) hK
  intro V _ G Z S L A cell E n size apex ex sys faith clean sup acts
  let x : Stage c t G S Z 1 0 N D c.top :=
    { f := L, cell := cell, net := E, m := 0+1, euler := rfl, surf := A, sys := sys
      faith := faith, no := ex, supp := sup, clean := clean
      load := fun _ => c.top
      total := by simp
      cells := fun i => ((acts i).loaded v (faith.narrow i) ex).mono size le_rfl le_rfl }
  exact done x _ _ _ _ le_rfl (by omega) (by omega) le_rfl

/-- With no vertices in the excluded clique the hypothesis is empty. -/
theorem structureAt_zero : Problem.StructureAt.{u} 0 := by
  refine ⟨0,0,0,0,0,?_⟩
  intro V _ G _ no
  exact (no ⟨fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩).elim

#print axioms Advances.structureAt
#print axioms structureAt_zero

end GNRS.Tiles
