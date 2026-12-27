import Proofs.Combinatorics.GNRSDiscPath

/-!
# Biconnectivity on a specified support

Labels outside the support are irrelevant. Deleting any one
vertex leaves every two distinct surviving sites joined by a
path in the support. The two endpoints may also be identical.
-/

namespace GNRS.Tiles
open SimpleGraph

/-- Connectivity before and after a single vertex deletion. -/
def Biconnected {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  (G.induce S).Connected ∧ ∀ a : V, ∀ x ∈ S, x ≠ a → ∀ y ∈ S, y ≠ a →
    Disc.Via G (S \ {a}) x y

#print axioms Biconnected

end GNRS.Tiles
