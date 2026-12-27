import Proofs.Combinatorics.GNRSAssemblyLocal
import Proofs.Combinatorics.GNRSAssemblyScheduleLaw

/-!
# Assembly on a tree of pieces

Theorem `thm:assembly` of the GNRS article. The local core law uses
the reweightable componentwise bound, while the separator law uses
the adhesion bound and padding. The two laws are constructed for the
same prescribed height, with their constants fixed before the host.
-/

namespace GNRS.Assembly

universe u

/-- Supply both inputs to the uniform assembly argument. A single
positive upper bound on adhesion works also for a one-bag tree and
for the case `k = 0`. -/
theorem construction : Construction.{u} := by
  intro k b β α π hβ hα ha hπ
  let B := Schedule.Parameters.choose (k := max 1 k) (by omega) hα ha hπ
  refine ⟨B.rates, Core.localFactor k α π β, Core.localFactor_pos k hα hπ hβ, ?_⟩
  intro V _ _ G gc n T P cores l hl pad h hh
  obtain ⟨C,hC,localPair⟩ := Core.from_cores P gc hl cores hβ pad hα (by linarith only [ha]) hh
  obtain ⟨o,ho⟩ := P.bag_nonempty gc 0
  obtain ⟨E,hE,tests⟩ := B.separator P gc hl ho pad hh
  exact ⟨C,E,o,ho,hC,hE,localPair,tests⟩

/-- Uniform assembly on trees of pieces, including deleted joining
edges. Each prescribed contraction has a finite cut law with the
given height differences and both metric bounds on every pair. -/
theorem assembly : AssemblyTheorem.{u} :=
  assembly_of_construction construction

#print axioms construction
#print axioms assembly
end GNRS.Assembly
