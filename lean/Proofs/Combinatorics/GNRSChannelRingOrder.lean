import Proofs.Combinatorics.GNRSChannelRingIndices

/-!
# The two directions in which a bank can occur

Read each sequence from the inner corner to the outer corner,
then to the spare cut. The two sides of a sector require opposite
directions in the chosen linear order of the old wheel.
-/

namespace GNRS.Flat.Channel.Fan
open Bend

variable {n w l m z r d : ℕ} {o : Fin n} {f : Fin w → Fin n}

structure LeftOrder (o : Fin n) (d : ℕ) (b : Bank n) : Prop where
  spare : clock o b.spare < clock o b.outer
  outer : clock o b.outer < clock o (b.rail d)
  inner : clock o (b.rail 0) < clock o b.inner
  rail : ∀ i j, i < j → j ≤ d → clock o (b.rail j) < clock o (b.rail i)

structure RightOrder (o : Fin n) (d : ℕ) (b : Bank n) : Prop where
  spare : clock o b.outer < clock o b.spare
  outer : clock o (b.rail d) < clock o b.outer
  inner : clock o b.inner < clock o (b.rail 0)
  rail : ∀ i j, i < j → j ≤ d → clock o (b.rail i) < clock o (b.rail j)

namespace Selection
variable (h : Selection w l m z r d)

theorem before_up (i) (hi : i ≤ d) : h.slot l < h.slot (up l i) ∧ h.slot (up l i) < h.slot m :=
  ⟨h.before (h.up_mem _ hi).1 ((h.up_mem _ hi).2.trans (h.mz.trans h.zr)).le,
    h.before (h.up_mem _ hi).2 (h.mz.trans h.zr).le⟩

theorem before_down (i) (hi : i ≤ d) :
    h.slot z < h.slot (down r i) ∧ h.slot (down r i) < h.slot r :=
  ⟨h.before (h.down_mem _ hi).1 (h.down_mem _ hi).2.le,
    h.before (h.down_mem _ hi).2 le_rfl⟩

theorem up_order (i j) (ij : i < j) (jd : j ≤ d) : h.slot (up l i) < h.slot (up l j) :=
  h.before (up_lt ij) ((h.up_mem _ jd).2.trans (h.mz.trans h.zr)).le

theorem down_order (i j) (ij : i < j) (jd : j ≤ d) : h.slot (down r j) < h.slot (down r i) :=
  h.before (h.down_lt ij jd) (h.down_mem _ (ij.le.trans jd)).2.le

theorem first_spare : h.slot m < h.slot (m+1) :=
  h.before (Nat.lt_succ_self _) (by have := h.mz; have := h.zr; omega)

theorem last_spare : h.slot (z-1) < h.slot z :=
  h.before (by have := h.mz; omega) h.zr.le

theorem spares : h.slot (m+1) < h.slot (z-1) :=
  h.before (by have := h.middle; omega) (by have := h.zr; omega)

theorem early_increasing (inc : StrictMono (clock o ∘ f)) : RightOrder o d (h.early f) :=
  ⟨inc h.first_spare,inc (h.before_up _ le_rfl).2,inc (h.before_up _ (Nat.zero_le _)).1,
    fun i j h' u => inc (h.up_order i j h' u)⟩

theorem late_increasing (inc : StrictMono (clock o ∘ f)) : LeftOrder o d (h.late f) :=
  ⟨inc h.last_spare,inc (h.before_down _ le_rfl).1,inc (h.before_down _ (Nat.zero_le _)).2,
    fun i j h' u => inc (h.down_order i j h' u)⟩

theorem early_decreasing (dec : StrictAnti (clock o ∘ f)) : LeftOrder o d (h.early f) :=
  ⟨dec h.first_spare,dec (h.before_up _ le_rfl).2,dec (h.before_up _ (Nat.zero_le _)).1,
    fun i j h' u => dec (h.up_order i j h' u)⟩

theorem late_decreasing (dec : StrictAnti (clock o ∘ f)) : RightOrder o d (h.late f) :=
  ⟨dec h.last_spare,dec (h.before_down _ le_rfl).1,dec (h.before_down _ (Nat.zero_le _)).2,
    fun i j h' u => dec (h.down_order i j h' u)⟩

#print axioms before_up
#print axioms before_down
#print axioms up_order
#print axioms down_order
#print axioms first_spare
#print axioms last_spare
#print axioms spares
#print axioms early_increasing
#print axioms late_increasing
#print axioms early_decreasing
#print axioms late_decreasing
end Selection
end GNRS.Flat.Channel.Fan
