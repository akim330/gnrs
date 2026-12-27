module

public import Proofs.Combinatorics.GNRSFinishConstants
public import Proofs.Combinatorics.GNRSExtractingTheorem
public import Proofs.Combinatorics.GNRSCappingStage
public import Proofs.Combinatorics.GNRSOpeningTwin
public import Proofs.Combinatorics.GNRSJoiningStage
public import Proofs.Combinatorics.GNRSPartingSides
public import Proofs.Combinatorics.GNRSClosingExitStage

/-!
# The GNRS theorem

For every finite graph H there is a constant C such that the shortest
path metric of every finite connected graph without an H minor, for all
positive edge lengths, embeds into a finite-dimensional real ℓ₁ space
with distortion at most C. The statement is `GNRS.Problem.Conjecture`.

The last input was the structure theorem for graphs without a large
clique minor. It is proved by surgeries on a drawing with finitely many
cells, and each surgery consists of the six stages combined here.
-/

@[expose] public section

namespace GNRS

universe u v

/-- The Gupta–Newman–Rabinovich–Sinclair conjecture, with no hypotheses. -/
theorem gnrs : Problem.Conjecture.{u,v} :=
  Tiles.gnrs_of_stages Tiles.extracting Tiles.capping Tiles.opening
    (fun _ _ _ _ le => Tiles.joining le) Tiles.parting Tiles.closing
end GNRS
