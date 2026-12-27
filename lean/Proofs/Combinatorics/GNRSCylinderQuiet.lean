import Proofs.Combinatorics.GNRSCylinderHost
import Proofs.Combinatorics.GNRSCylinderProtected
import Proofs.Combinatorics.GNRSDepthQuiet

/-!
# Testing every circuit of a controlled flat wall

The choice of the retained circuit is made after compression.
If the exterior at *any* interior level has no order-k crooked
transaction, a central piece of width 16 k + 20 follows on
restoration. No condition on the other levels is needed.
-/

noncomputable section
open scoped Classical
namespace GNRS
open SimpleGraph Set Depth Disc

universe u

variable {V : Type u} {a b k g p t n d : ℕ} {G H P : SimpleGraph V}
  {Z K R S T D : Set V}

lemma Depth.Central.restrict (c : Central G T a g p k) (sub : S ⊆ T) :
    Central G S a g p k := by
  obtain ⟨B,F,h,r⟩ := c
  exact ⟨B,F,sub.trans h,r⟩

namespace Flat

variable [Fintype V] {D₀ : Column.Rotation P} {U : Channel P n d}

/-- The same graph has a large crooked transaction at every
possible depth and for every consistent orientation of the
circuit. The transactions need not be mutually disjoint. -/
def Crowded (G : SimpleGraph V) (Z K R : Set V) (D₀ : Column.Rotation P)
    (U : Channel P n d) (k : ℕ) : Prop :=
  ∀ b, 0 < b → b < d →
    ∀ h : Halo G Z K R D₀ (U.wheel b).rim, Oriented U b h →
      Ear.Crooked h.rest h.society (U.wheel b).rim.get k

/-- Require just one marked rim. A later operation is free
to move across all the other circuits. -/
def Retains (G : SimpleGraph V) (U : Channel P n d) (a g p k : ℕ) : Prop :=
  ∃ b ≤ d, Central G (nodes (U.wheel b).rim) a g p (8*k+10)

lemma quiet_level (apex : Z.ncard ≤ a) (big : 4 ≤ k)
    (quiet : ¬ Crowded G Z K R D₀ U k) : Retains G U a g p k := by
  unfold Crowded at quiet
  push Not at quiet
  obtain ⟨b,_,bd,h,_,absent⟩ := quiet
  have c := quiet_center (g := g) (p := p) h.disk h.cycle.long apex big absent
  exact ⟨b,bd.le,c.restrict fun _ m => .inl (List.mem_iff_get.mp m)⟩

/-- The root of the decomposition may be selected in the
compressed graph. The two costs are paid by the same bound. -/
theorem Retains.local_piece {X : Set V} {r m : ℕ} {M : Grid.Model G m}
    (c : Retains H U a g p k) (link : Grid.WellLinked G X) (track : Tracks G M X r)
    (compression : Compression G H T (a+3))
    (rows : ∀ i ≤ d, nodes (U.wheel i).rim ⊆ T ∧ Structure.Hits M (nodes (U.wheel i).rim))
    (order : a + (16*k+19) < r) (size : 2*r ≤ X.ncard) :
    ∃ B F, Structure.LocalPiece G Set.univ X (a + (16*k+19)) a g p (16*k+20) B F := by
  obtain ⟨b,bd,z⟩ := c
  obtain ⟨sub,hit⟩ := rows b bd
  have piece := compression.restore sub (by omega) z
  rw [show 16*k+19 = max 3 (2*(8*k+10-1)+1) by omega,
    show 16*k+20 = 2*(8*k+10-1)+2 by omega]
  exact piece.local_piece link track hit (by omega) size

#print axioms Crowded
#print axioms Retains
#print axioms quiet_level
#print axioms Retains.local_piece
#print axioms Depth.Central.restrict

end Flat
end GNRS
