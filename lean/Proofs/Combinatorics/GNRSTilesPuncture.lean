import Proofs.Combinatorics.GNRSTilesPoleFace
import Proofs.Combinatorics.GNRSCylinderSheets

/-!
# Reopening a facial boundary in a planar sheet

The chosen inner face consists precisely of its rim vertices and
the forward arrows of that rim. Removing the open face therefore
loses no vertices and no ordinary graph edges.
-/

noncomputable section
open scoped Classical
namespace GNRS
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Tiles

universe u
variable {V : Type u} [Fintype V] {G P E : SimpleGraph V} {L M N : List V}
  {S T Z K R : Set V} {D : Rotation P}
  {n d i j : ℕ} {U : Channel P n d}

namespace Round.Sheet
variable (C : Sheet D K L) (H : Sheet D K M)
  (face : H.face = nodes M) (steps : ∀ x y, (x,y) ∈ H.arrows ↔ Next M x y)
  (sep : Disjoint (nodes L) (nodes M))

include steps sep in
theorem puncture_edges : C.strip H = Tiles.tile C.graph C.face L := by
  ext x y
  rw [C.strip_iff H sep]
  refine ⟨And.left,fun p => ⟨p,or_iff_not_imp_left.mpr fun q => ?_⟩⟩
  have e := H.tile_iff.mp (not_not.mp q)
  exact e.imp (steps x y).mp (steps y x).mp

include face steps sep in
theorem puncture (conn : Biconnected P K) (sub : nodes M ⊆ C.face) :
    Tiles.Ring (Tiles.tile C.graph C.face L) C.face L M ∧
      Biconnected (Tiles.tile C.graph C.face L) C.face := by
  have eq : C.zone H = C.face := by simp [zone,face]
  have result := C.ring H conn sub (by rwa [face])
  rwa [C.puncture_edges H steps sep,eq] at result

#print axioms puncture_edges
#print axioms puncture
end Round.Sheet

end GNRS
