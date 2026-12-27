import Proofs.Combinatorics.GNRSFlatCylinder
import Proofs.Combinatorics.GNRSFlatRays

/-!
# Flat disk extraction from a controlled square minor

The number of exceptions is fixed before the desired cylinder size.
A sufficiently large input grid supplies many aligned windows, each
large enough for the requested annulus. The jump and corner routing
arguments give a clean uncrossed window. Cutting its planar torso
leaves the entire core strictly inside the disk and enough disjoint
rays from the core to obtain the cylindrical model. The original grid
coordinates certify control of low-order separations in the original
graph, before any deletions.
-/

namespace GNRS.Flat
open SimpleGraph

universe u

/-- Stronger fixed-size form. The disk uses the original graph,
and the only hypothesis involving X is control of the input grid. -/
theorem at_size (t r n : ℕ) (size : 4 ≤ n) (rn : r ≤ n) :
    ∃ R, ∀ {V : Type u} [Finite V] {G : SimpleGraph V} {X : Set V},
      ¬ Problem.Minor (⊤ : SimpleGraph (Fin t)) G →
      ∀ {m : ℕ}, R ≤ m → ∀ P : Grid.Model G m, P.Tracks X r →
      ∃ (Z D : Set V) (p : ℕ) (g : Fin p → V), Z.ncard ≤ Layout.exceptions t ∧
        Disk G Z D g G ∧ ∃ N : Grid.Model G n, Cylinder D g N ∧ Tracks G N X r := by
  obtain ⟨R,layout⟩ := Layout.exists_size t (side n) (Layout.count t)
  refine ⟨R,?_⟩
  intro V _ G X avoid m large P old
  obtain ⟨L⟩ := layout m large
  obtain ⟨M,sub⟩ := Mesh.trim P
  obtain ⟨Z,D,p,g,x,y,bound,disk,⟨A⟩⟩ := L.rays M size le_rfl avoid
  exact ⟨Z,D,p,g,bound,disk,A.tracked sub old le_rfl rn⟩

/-- The original target, including uniformity in r and in the host.
No size, connectivity or well-linkedness condition beyond the supplied
controlled grid is needed for this step. -/
theorem extraction : Extraction.{u} := by
  intro t
  refine ⟨Layout.exceptions t,?_⟩
  intro r _
  obtain ⟨R,force⟩ := at_size.{u} t r (max 4 r) (le_max_left _ _) (le_max_right _ _)
  refine ⟨max r R,le_max_left _ _,?_⟩
  intro V _ G X _ avoid _ _ m large P old
  have keep : P.Tracks X r := fun A B sep small right =>
    old A B sep (lt_of_lt_of_le small (le_max_left _ _)) right
  obtain ⟨Z,D,p,g,bound,disk,model⟩ := force avoid ((le_max_right _ _).trans large) P keep
  exact ⟨Z,D,p,g,G,bound,disk,max 4 r,le_max_right _ _,model⟩

#print axioms at_size
#print axioms extraction

end GNRS.Flat
