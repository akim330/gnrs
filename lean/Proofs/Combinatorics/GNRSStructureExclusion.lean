import Proofs.Combinatorics.GNRSAssemblyApices
import Proofs.Combinatorics.GNRSStructure
import Proofs.Combinatorics.GNRSCliqueTree

/-!
# Uniform clique bounds for sums of nearly cellular pieces

A residual component need only occur as a subgraph of a core.
The height and width estimates are unnecessary for these clique
bounds. This gives the converse implication on classes needed to
check the strength of the unweighted structure input.
-/

noncomputable section
open scoped Classical
namespace GNRS
open SimpleGraph Problem Assembly Finset

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {k n a g p w : ℕ}

namespace Vortex

/-- Excluded clique size after allowing all cuts in the specified
genus and number of poles, including the dummy pole. -/
def rank (g p w : ℕ) : ℕ :=
  5 + (3 * Core.bagBound g p w + 1) + 2 * Core.pathBound g p

lemma rank_pos (g p w : ℕ) : 0 < rank g p w := by
  unfold rank
  omega

/-- Use the cover at the special weighting for a proposed clique
minor. The number of covered geodesics is independent of that model. -/
theorem Core.excludes (C : Core G g p w) :
    ¬ Minor (⊤ : SimpleGraph (Fin (rank g p w))) G := by
  apply Geodesic.excludes C.connected
  intro l hl
  obtain ⟨Z,cover,F,Y,m,ex,⟨D⟩⟩ := C.cut l hl
  exact ⟨Z,cover,D.excludes_all ex.1⟩

omit [Fintype V] in
/-- First localize the connected minor, then use its component's
particular embedding in a core. -/
theorem Completed.excludes (h : Completed g p w G) :
    ¬ Minor (⊤ : SimpleGraph (Fin (rank g p w))) G := by
  apply Minor.exclude_components (rank_pos g p w)
  intro D m
  obtain ⟨W,_,H,⟨C⟩,f,inj,edge⟩ := h D
  exact C.excludes (m.injective_map f inj edge)

end Vortex

namespace Assembly.Pieces

variable {T : Decomposition G n} (P : Pieces T k)

/-- The purely graph-theoretic hypothesis on a whole tree.
Neither the weighting nor any exclusion on the host is an input. -/
def Cellular (a g p w : ℕ) : Prop :=
  ∀ i, ∃ Z : Set (T.bag i), Z.ncard ≤ a ∧ Vortex.Completed g p w ((P.piece i).induce Zᶜ)

/-- Each piece excludes a common clique, and this passes through
arbitrary repeated joining and deletion of joining edges. -/
theorem Cellular.excludes {P : Pieces T k} (c : P.Cellular a g p w) :
    ¬ Minor (⊤ : SimpleGraph (Fin (Vortex.rank g p w + a))) G := by
  apply P.excludes
  intro i
  obtain ⟨Z,hZ,h⟩ := c i
  exact Minor.add_apices hZ h.excludes

end Assembly.Pieces

#print axioms Vortex.rank_pos
#print axioms Vortex.Core.excludes
#print axioms Vortex.Completed.excludes
#print axioms Assembly.Pieces.Cellular
#print axioms Assembly.Pieces.Cellular.excludes

end GNRS
