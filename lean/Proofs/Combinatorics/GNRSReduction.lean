import Proofs.Combinatorics.GNRSStructureExclusion
import Proofs.Combinatorics.GNRSAssemblyTheorem
import Proofs.Combinatorics.GNRSPlanarHeight

/-!
# GNRS from the unweighted structure theorem and two metric inputs

The assembly theorem is now a proved dependency. The two metric
premises left in this implication are the directed radial planar law
and the order and variation theorem for bounded treewidth. The third
premise concerns unweighted graphs only. The conclusion is the
original finite-dimensional real ℓ₁ conjecture, with independent
universe levels for the host and the excluded graph.
-/

noncomputable section
open scoped Classical
namespace GNRS
open SimpleGraph Problem Assembly

universe u v

/-- Uniform height estimates on the whole class of trees of cellular
pieces, whether or not a host exclusion was supplied. The clique
bound here depends only on the structural parameters. -/
theorem Assembly.cellular_height (planar : PlanarHeight.{u})
    (width : Extend.WidthTheorem.{u}) (k a g p w : ℕ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.Connected →
      ∀ (n : ℕ) (T : Decomposition G n) (P : Pieces T k), P.Cellular a g p w → Prescribed G c := by
  obtain ⟨β,hb,_,step⟩ := Vortex.completed_height planar width g p w
  obtain ⟨c,hc,le,h⟩ := assembly.on_pieces (Vortex.rank g p w + a) k a hb
  refine ⟨c,hc,le,?_⟩
  intro V _ G gc n T P cell
  apply h V G gc cell.excludes n T P
  intro i
  obtain ⟨Z,hZ,done⟩ := cell i
  exact ⟨Z,hZ,step done⟩

namespace Problem

/-- Independent of the specific proposed solution of the planar case. -/
theorem reduction_of_structure (structure_input : StructureTheorem.{u})
    (width : Extend.WidthTheorem.{u}) : PlanarReduction.{u} :=
  fun planar r => (structure_input r).uniform assembly planar width

/-- The three required inputs are explicit premises, with no
additional assumptions on metrics, disconnected residual cores,
tangencies at the cuts, or clique-sum depth. -/
theorem conjecture_of_structure (structure_input : StructureTheorem.{u})
    (radial : Trace.PlanarRadial.{u}) (width : Extend.WidthTheorem.{u}) :
    Conjecture.{u,v} :=
  conjecture_of_radial radial (reduction_of_structure structure_input width)

#print axioms Assembly.assembly
#print axioms Assembly.cellular_height
#print axioms reduction_of_structure
#print axioms conjecture_of_structure

end Problem
end GNRS
