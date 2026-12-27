module

public import Proofs.Combinatorics.GNRSTilesCutSystem

/-!
# One protected active society

M is the rim on the bare surface, L is the rim nearest to the
remaining society. The annulus graph has no virtual edges. All
channel and halo statements use the actual internal cell graph.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner

universe u
variable {V : Type u} {G P E : SimpleGraph V} {L M N : List V}
  {S T Z K R C : Set V} {n d i j t : ℕ} {U : Channel P n d}

/-- A protected ring of depth d with n columns at one bare rim. -/
structure Active (E : SimpleGraph V) (T Z : Set V) (M : List V) (n d : ℕ) where
  P : SimpleGraph V
  K : Set V
  L : List V
  U : Channel P n d
  ring : Ring P K L M
  robust : Biconnected P K
  crossing : Crossing U K (nodes L) (nodes M)
  sub : K ⊆ T
  real : P ≤ internal E T
  casing : Casing (internal E T) P Z K (nodes L)

end GNRS.Tiles
