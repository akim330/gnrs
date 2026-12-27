import Proofs.Combinatorics.GNRSGridInterfaces
import Proofs.Combinatorics.GNRSDiscPath

/-!
# Cuts and fans at a deleted apex

Notation for Kawarabayashi, Thomas and Wollan, arXiv:2010.12397,
`secSpaths.tex` (Lemma `sep1-2`) and `secMainLemma_exact.tex` (Step 15).
All sets use the original vertex type, including the endpoints of
a linkage taken in an induced graph.
-/

namespace GNRS.Fan
open SimpleGraph

variable {V : Type*}

/-- A linkage in the specified vertex set. The two endpoint predicates
are restricted to this set too. -/
abbrev Inside (G : SimpleGraph V) (S X Y : Set V) (m : ℕ) : Prop :=
  Grid.Linkage (G.induce S) (Subtype.val ⁻¹' X) (Subtype.val ⁻¹' Y) m

/-- A fan of paths from z to the rim Y. Different paths may meet only
at z. In Step 15 the apex is outside Y. -/
def Direct (G : SimpleGraph V) (z : V) (Y : Set V) (m : ℕ) : Prop :=
  ∃ b : Fin m → V, ∃ p : ∀ i, G.Walk z (b i),
    (∀ i, b i ∈ Y ∧ (p i).IsPath) ∧
    ∀ i j, i ≠ j → ∀ v, v ∈ (p i).support → v ∈ (p j).support → v = z

/-- The layer data used on either side in Step 15. J is the vertex set
of the inner graph and U is its boundary. The layers are pairwise
disjoint and connected. Each is reached by at least r disjoint spokes
from the rim, and is the cut of a separation with z strictly inside
and Y strictly outside. Its closed inner side lies in J together with z,
and its open inner side misses U except possibly at z. The spoke
linkages for different layers can reuse vertices. -/
def Layers (G : SimpleGraph V) (z : V) (Y J U : Set V) (r : ℕ) : Prop :=
  ∃ C : Fin r → Set V, (Pairwise fun i j => Disjoint (C i) (C j)) ∧
    ∀ i, (G.induce (C i)).Connected ∧ (∃ m : ℕ, r ≤ m ∧ Grid.Linkage G Y (C i) m) ∧
      ∃ D E : Set V, Grid.Separation G D E ∧ C i = D ∩ E ∧
        z ∈ D \ E ∧ Y ⊆ E \ D ∧ D ⊆ insert z J ∧ D \ E ⊆ insert z (J \ U)

#print axioms Inside
#print axioms Direct
#print axioms Layers
end GNRS.Fan
