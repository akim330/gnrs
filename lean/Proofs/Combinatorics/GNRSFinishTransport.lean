import Proofs.Combinatorics.GNRSSurgeryState

/-!
# Cells that a surgery does not touch

A surgery deletes a set W inside one cell. Another cell T is disjoint
from W, so its graph has no edge at W. Its protected ring remains
protected after W is added to the exceptional set, with the same
circuits, gates and residual graphs. All patterns and all crooked
transactions are therefore the same before and after.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend

universe u
variable {V : Type u} [Fintype V] {E : SimpleGraph V} {M : List V}
  {T Z W : Set V} {n d s : ℕ}

namespace Active
variable (a : Active E T Z M n d) (off : Disjoint T W)

/-- The same ring, seen with the larger exceptional set. -/
def widen : Active E T (Z ∪ W) M n d where
  P := a.P
  K := a.K
  L := a.L
  U := a.U
  ring := a.ring
  robust := a.robust
  crossing := a.crossing
  sub := a.sub
  real := a.real
  casing :=
    { a.casing with
      clean := Set.disjoint_union_right.mpr ⟨a.casing.clean,off.mono_left a.sub⟩
      full := fun _ _ m r z e => a.casing.full m r (fun q => z (.inl q)) e }

variable {a off} {D : Column.Rotation a.P} {L : List V}

/-- Add W to the exceptional set of a cut. -/
def up (off : Disjoint T W) (h : Halo (internal E T) Z a.K (nodes a.L) D L) :
    Halo (internal E T) (Z ∪ W) a.K (nodes a.L) D L :=
  ⟨(a.widen off).casing,h.cycle,h.index,h.sign,h.unit,h.shore⟩

/-- Remove W from the exceptional set of a cut. -/
def down (h : Halo (internal E T) (Z ∪ W) a.K (nodes a.L) D L) :
    Halo (internal E T) Z a.K (nodes a.L) D L :=
  ⟨a.casing,h.cycle,h.index,h.sign,h.unit,h.shore⟩

/-- No edge of the cell ends in W, so the residual graph is the same. -/
theorem down_rest (off : Disjoint T W)
    (h : Halo (internal E T) (Z ∪ W) a.K (nodes a.L) D L) : (down h).rest = h.rest := by
  ext x y
  constructor
  · intro e
    have m := e.1.1.2
    exact ⟨e.1,not_or.mpr ⟨e.2.1,Set.disjoint_left.mp off m.1⟩,
      not_or.mpr ⟨e.2.2,Set.disjoint_left.mp off m.2⟩⟩
  exact fun e => ⟨e.1,fun z => e.2.1 (.inl z),fun z => e.2.2 (.inl z)⟩

theorem down_oriented {r : ℕ}
    {h : Halo (internal E T) (Z ∪ W) a.K (nodes a.L) D (a.U.wheel r).rim}
    (o : Oriented a.U r h) : Oriented a.U r (down h) := ⟨o.before,o.after⟩

theorem down_cuts (c : (a.widen off).Cuts D) : a.Cuts D := by
  refine ⟨⟨c.nest.near,c.nest.mid,fun r lo hi => ?_⟩,fun i lo hi h => ?_⟩
  · obtain ⟨h,o⟩ := c.nest.orient r lo hi
    exact ⟨down h,down_oriented o⟩
  exact c.layer i lo hi (up off h)

theorem Routed.back {r : ℕ} {Q : Family n → Prop} (h : (a.widen off).Routed r Q) :
    a.Routed r Q := by
  obtain ⟨D,c,l,o,F,B,m,q,e⟩ := h
  exact ⟨D,down_cuts c,down l,down_oriented o,F,B,m,q,e⟩

/-- Every bound on patterns is inherited. -/
theorem Free.widen {Q : Family n → Prop} (h : a.Free s Q) (off : Disjoint T W) :
    (a.widen off).Free s Q :=
  fun r lo hi w => h r lo hi w.back

theorem Turbulent.back {k : ℕ} (h : (a.widen off).Turbulent k) : a.Turbulent k := by
  obtain ⟨D,c,l,o,w⟩ := h
  refine ⟨D,down_cuts c,down l,down_oriented o,?_⟩
  exact (congrArg (fun H => Ear.Crooked H (T ∩ (down l).society)
    (a.U.wheel (d-1)).rim.get k) (down_rest off l)).mpr w

#print axioms widen
#print axioms up
#print axioms down
#print axioms down_rest
#print axioms down_oriented
#print axioms down_cuts
#print axioms Routed.back
#print axioms Free.widen
#print axioms Turbulent.back

end Active
end GNRS.Tiles
