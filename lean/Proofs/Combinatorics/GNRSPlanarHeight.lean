import Proofs.Combinatorics.GNRSHeightProperty
import Proofs.Combinatorics.GNRSNormalized
import Proofs.Combinatorics.GNRSPlanarClosure
import Proofs.Combinatorics.GNRSRadialSuffix

/-!
# From the directed radial theorem to arbitrary prescribed heights

This proves the implication from the radial input of §3 to the
prescribed-height conclusion of §6 in `Papers/gnrs-article.tex`.
The input quantifies over roots and lengths. The output handles
every real contraction on the original weighted graph.
-/

noncomputable section
namespace GNRS
open SimpleGraph Trace Problem Changing

universe u v

/-- Choose the slope from the padding bound for the excluded clique
of order five. All subsequent constants are independent of the graph,
the two refinements, the weights and the prescribed contraction. -/
theorem Trace.PlanarRadial.planarHeight (rad : PlanarRadial.{u}) :
    PlanarHeight.{u} := by
  have ha := Calibration.a_pos 5
  obtain ⟨θ, c, ht, hc, h⟩ := rad.suffixInput
    (show 0 < Calibration.a 5 / 16 by positivity) (by linarith only [Calibration.a_le 5])
  obtain ⟨P⟩ := Parameters.exists_uniform 5 ht
  have hk : 4 ≤ 5 := by decide
  refine ⟨min 1 (P.lower c), lt_min zero_lt_one (P.lower_pos hc), min_le_left _ _, ?_⟩
  intro V _ G gc ex
  refine Prescribed.weaken (c := P.lower c) ⟨gc, ?_⟩ (min_le_right _ _)
  exact arbitrary_height_of_family hk (P.normalized hk hc) (@TwoExcluded)
    (fun m T S _ => T.sub_two S m) h G gc ex.1 ex

/-- Explicit dependencies for the GNRS statement. Neither the radial
column construction nor the reduction from arbitrary excluded cliques
is assumed by any of the definitions. -/
theorem Problem.conjecture_of_radial (rad : PlanarRadial.{u})
    (structural : PlanarReduction.{u}) : Conjecture.{u,v} :=
  conjecture_of_planar_reduction rad.planarHeight structural

#print axioms Trace.PlanarRadial.planarHeight
#print axioms Problem.conjecture_of_radial

end GNRS
