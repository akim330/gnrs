import Proofs.Combinatorics.GNRSDepthOrder
import Proofs.Combinatorics.GNRSGridMenger

/-!
# From bounded transactions to an ordered vortex torso

Use the proved finite vertex Menger theorem, then choose nested
minimum separations through all proper prefix cuts. Each adhesion
has fewer than `k` vertices. Retaining these adhesions and the rim
gives at most `2 * (k-1) + 1` vertices per bag. A discarded
component only meets one such bag, and its attachment may be
completed to a clique there.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Grid

universe u
variable {V : Type u} {G : SimpleGraph V} {A B C D S T X Y : Set V}
  {n k t r : ℕ} {rim : Fin n → V}


variable [Fintype V]

/-- A full path decomposition of bounded adhesion with an occurrence
of the prescribed site in each bag, before discarding any regions. -/
theorem Bounded.sequence (h : Bounded G rim k) (hn : 0 < n) (hk : 0 < k) :
    Nonempty (Sequence G rim k) := (h.separable Grid.menger).sequence hn hk

/-- Bounded bag size after separating the large regions. See
`Torso.component` and `Torso.separates` for the attachments,
`Torso.completion` for the added edges, and `Torso.occurs`
and `Torso.mapped` for the order graph condition. -/
theorem Bounded.torso (h : Bounded G rim k) (hn : 0 < n) (hk : 0 < k) :
    Nonempty (Torso G rim k) := decompose Grid.menger hn hk h

#print axioms Bounded.sequence
#print axioms Bounded.torso
#print axioms Torso.component
#print axioms Torso.separates
#print axioms Torso.completion
#print axioms Torso.occurs
#print axioms Torso.mapped

end GNRS.Depth
