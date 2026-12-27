import Proofs.Combinatorics.GNRSStripRungs
import Proofs.Combinatorics.GNRSStripIntact

/-!
# Clearing a quiet window by its two collars

Use the actual graph induced on the surviving local area for the
crossing test. The outer rail additionally has the two extreme
spare bars, enabling the crossed connections in the original host.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Ear Set List

variable {V : Type*} {G : SimpleGraph V} {S R Z : Set V} {p w h k n : ℕ}
    {M : Belt G S p w h k} {m : Marks M R} {i : Fin n}
    {U : Blocks w n} {d : Corners V}

namespace Marks

variable (m : Marks M R) (U : Blocks w n) (i : Fin n)

def high := arc (m.block true) (U.base i+1) (U.base i+U.count i+1)
def low := (arc (m.block false) (U.base i+1) (U.base i+U.count i+1)).reverse

/-- The upper and lower collars have independent planar graphs.
Their frontiers are not required to be joined. -/
structure Collars (Z : Set V) where
  I : Set V
  deep : I ⊆ M.area U i Z \ R
  top : Frontier (Steiner.internal G (M.area U i Z)) I (m.high U i) (m.low U i)
  bot : Frontier (Steiner.internal G (M.area U i Z)) I (m.low U i) (m.high U i)
  left : Rungs (Steiner.internal G (M.area U i Z)) I (M.area U i Z \ R) (m.gates U i)
  right : Rungs (Steiner.internal G (M.area U i Z)) I (M.area U i Z \ R) (m.gates U i)
  separate : ∀ i j, left.pin i ≠ right.pin j
  above : ∀ j, Barrier (Steiner.internal G (M.area U i Z)) I (m.high U i) (left.row j)
  below : ∀ j, Barrier (Steiner.internal G (M.area U i Z)) I (m.low U i) (right.row j)

variable {m U i}
theorem Collars.clear [Finite V] (c : m.Collars U i Z) (quiet : M.Quiet U Z i) :
    Clear G (M.area U i Z) (m.rim (U.left i-1) (U.right i+1+1)) := by
  let D := M.area U i Z
  let X := Steiner.internal G D
  let J := D \ R
  have eq : D ∩ R = nodes (m.edgeList U i) := by rw [m.edge_eq]; exact m.rim_area quiet
  have off : Disjoint (nodes (m.edgeList U i)) J := by
    rw [← eq]
    exact Set.disjoint_left.mpr fun _ h t => t.2 h.2
  have cover : D \ nodes (m.edgeList U i) ⊆ J := by
    rw [← eq]
    exact fun _ h => ⟨h.1,fun r => h.2 ⟨h.1,r⟩⟩
  have nd : (m.edgeList U i).Nodup := m.rim_nd _ (U.space i).le
  have stay : ∀ ⦃x y⦄, X.Adj x y → y ∈ D := fun _ _ e => e.2.2
  obtain ⟨H,⟨collar⟩⟩ := make_collar (m.ports U i) nd c.left c.right c.separate
    c.top c.bot c.above c.below c.deep sdiff_subset stay off cover
  have : NeZero (2*U.count i) := ⟨by unfold Blocks.count; omega⟩
  rw [← m.edge_eq]
  obtain ⟨a⟩ := m.corridor U i Z
  exact quiet.clear (X := X) (fun _ _ e => e.1) (fun _ u _ v e => ⟨e,u,v⟩) collar a


/-- The window-selection theorem with interior bar preservation.
The prescribed reserve for a window can be the full part of its
two radial collars needed to certify the barrier tests. -/
theorem strip [Finite V] (m : Marks M R) (U : Blocks w n)
    (a b : Fin n → ℕ) (pos : ∀ i, Position U i (a i) (b i))
    (reserve : Fin n → Set V) (dis : ∀ i j, i ≠ j → Disjoint (reserve i) (reserve j))
    (wide : cost p ≤ n) (excluded : ¬ Problem.Minor (completeGraph (Fin p)) G)
    (bands : ∀ (Z : Finset V) (i : Fin n), Z.card ≤ 2*Flat.Mesh.jumpCost p →
      Disjoint (reserve i) (Z : Set V) → M.Quiet U Z i → Nonempty (m.Collars U i Z)) :
    ∃ (Z : Finset V) (i : Fin n), ∃ d A T X Y F, Z.card ≤ 2*Flat.Mesh.jumpCost p ∧
      Label m (U.left i-1) (a i) (b i) (U.right i+1) d ∧
      Insert G S R Z d A T X Y F ∧ m.Intact (a i) (b i) d Z A T X Y := by
  obtain ⟨Z,i,size,clean,q⟩ := M.find U reserve dis wide excluded
  obtain ⟨c⟩ := bands Z i size clean q
  obtain ⟨d,l⟩ := (pos i).label m
  obtain ⟨A,T,X,Y,F,patch,safe⟩ := m.intact q (pos i) l (c.clear q)
  exact ⟨Z,i,d,A,T,X,Y,F,size,l,patch,safe⟩

end Marks
#print axioms Marks.high
#print axioms Marks.low
#print axioms Marks.Collars
#print axioms Marks.Collars.clear
#print axioms Marks.strip
end GNRS.Strip
