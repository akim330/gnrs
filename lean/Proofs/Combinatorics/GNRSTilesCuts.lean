import Proofs.Combinatorics.GNRSTilesHalo
import Proofs.Combinatorics.GNRSChannelRingSeparated

/-!
# All interior cuts of one channel, in a single rotation

First expose M as a face. Every interior wheel separates L from M,
so its opposite core contains the entire exposed face. Puncturing
therefore recovers a ring on precisely that core, with all its
ordinary adjacencies. The rotation is fixed before the row is chosen.
-/

noncomputable section
open scoped Classical
namespace GNRS
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Tiles

universe u
variable {V : Type u} [Fintype V] {G P E : SimpleGraph V} {L M N : List V}
  {S T Z K R : Set V} {D : Rotation P}
  {n d i j : ℕ} {U : Channel P n d}

namespace Tiles.Crossing

variable (w : Crossing U K (nodes L) (nodes M)) (B : Tiles.Ring P K L M)
  (conn : Biconnected P K)
include w B

/-- The sign of any halo on this row is determined by the old
perimeter. No new compatibility condition on the indexing is needed. -/
theorem inside (hi : 0 < i) (id : i < d)
    (h : Halo G Z K (nodes L) D (U.wheel i).rim) :
    nodes M ⊆ h.core := by
  obtain ⟨σ,_,left,right,_⟩ := w.ring B h.index hi id
  obtain ⟨x,hx⟩ := Disc.inhabited B.circuit.connected
  have eq : σ = h.sign := (left _ hx).2.symm.trans (h.shore _ hx).2
  intro y hy
  exact ⟨B.swap.inside hy,.inr ((right _ hy).2.trans (congrArg Neg.neg eq))⟩

include conn

theorem core_ring (H : Sheet D K M)
    (face : H.face = nodes M) (steps : ∀ x y, (x,y) ∈ H.arrows ↔ Next M x y)
    (hi : 0 < i) (id : i < d) (h : Halo G Z K (nodes L) D (U.wheel i).rim) :
    Tiles.Ring (h.sheet conn).graph h.core (U.wheel i).rim M ∧
      Biconnected (h.sheet conn).graph h.core := by
  have apart := (Set.disjoint_union_right.mp (w.later _ hi id.le)).2
  have result := (h.sheet conn).puncture H face steps apart conn (w.inside B hi id h)
  rwa [h.sheet_core conn,h.supported conn] at result

/-- Choose one rotation furnishing a nest and a valid collar at
every intermediate wheel of the channel. -/
theorem cuts (base : Casing G P Z K (nodes L)) :
    ∃ D : Rotation P, Nest G Z K (nodes L) D U ∧
      ∀ i, 0 < i → i < d → ∀ h : Halo G Z K (nodes L) D (U.wheel i).rim,
        Tiles.Ring (h.sheet conn).graph h.core (U.wheel i).rim M ∧
        Biconnected (h.sheet conn).graph h.core ∧
        ∀ (T : Set V) (E : SimpleGraph V), K ⊆ T →
          (∀ x ∈ T, ∀ y ∈ T, E.Adj x y → G.Adj x y ∧ x ∉ Z ∧ y ∉ Z) →
          Collar E T M (h.sheet conn).graph h.core (U.wheel i).rim h.rest (T ∩ h.society) := by
  obtain ⟨D,H,face,steps⟩ := B.swap.facial conn.1
  refine ⟨D,w.nest D base,?_⟩
  intro i hi id h
  obtain ⟨ring,b⟩ := w.core_ring B conn H face steps hi id h
  exact ⟨ring,b,fun _ _ sub ok => h.collar conn ring sub ok⟩

#print axioms inside
#print axioms core_ring
#print axioms cuts

end Tiles.Crossing
end GNRS
