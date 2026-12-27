import Proofs.Combinatorics.GNRSColumnGeometryPlanar
import Proofs.Combinatorics.GNRSColumnStep

/-!
# The directed planar radial law

The excluded minors give a noncrossing order on the columns of any
rooted shortest-path tree. On these columns, use the policy verified
in `GNRSColumnStep` and iterate with the common mesh selected for
the finite schedule. This supplies both hypotheses of the schedule
argument with constants fixed independently of the input graph.

The final theorem uses the exact `GNRS.Trace.PlanarRadial` interface.
In particular the directed estimate sums a row only once if it has
any drop in the directed ball. Its witness may depend on the row.
-/

noncomputable section
namespace GNRS.Column
open SimpleGraph Problem Trace Root.Contour
universe u

-- The uniform success bound contains a large symbolic power.
attribute [local irreducible] Stage.gain Stage.chance

/-- Construct all the paired finite executions required for the
schedule average. We allow every positive mesh allowance η, hence
can take the upper cutoff ε to be one. -/
theorem localConstruction : LocalConstruction.{u} := by
  refine ⟨Stage.gain, 1/10^160, stepC, 1/10^120, 1, Stage.gain_pos, by norm_num,
    stepC_nonneg, by norm_num, zero_lt_one, ?_⟩
  intro m gap _ V inst G excluded gc _ l hl o base N η hη _
  obtain ⟨R⟩ := rooted gc hl o
  obtain ⟨D⟩ := R.contour_of_excluded excluded
  obtain ⟨E,est⟩ := (D.policy hη).experiment gap stepC_nonneg hη.le (by norm_num) base N
  exact ⟨R,D.links,E,est⟩

/-- The directed constant of the original two-system law is six.
The one-mass identity and both cost bounds hold for this same law. -/
theorem radialLaw_six :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧
      ∀ (W : Type u) [Fintype W] (F : SimpleGraph W), TwoExcluded F → RadialLaw F β 6 :=
  radialLaw_six_of_local localConstruction

/-- Uniform over all finite graphs excluding the ordinary minors K₅
and K₃,₃, positive symmetric edge lengths, and choices of root. -/
theorem planarRadial : GNRS.Trace.PlanarRadial.{u} :=
  planarRadial_of_local localConstruction

#check planarRadial
#print axioms localConstruction
#print axioms radialLaw_six
#print axioms planarRadial

end GNRS.Column
