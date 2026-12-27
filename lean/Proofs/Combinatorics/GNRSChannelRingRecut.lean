import Proofs.Combinatorics.GNRSChannelRingDisjoint
import Proofs.Combinatorics.GNRSChannelRingOrder

/-!
# Moving the initial cut past a gap

For the sector that wraps around the original origin, start the
new order at its own left spare column. The left bank is still
decreasing and the right bank increasing in that order.
-/

namespace GNRS.Flat.Channel.Fan
open Bend Set

variable {n d i : ℕ} {o u v w : Fin n} {b : Bank n}

theorem advance (h : clock o u ≤ clock o v) : offset u v + clock o u = clock o v := by
  unfold offset clock at *
  split_ifs at * <;> omega

theorem wrap (h : clock o v < clock o u) : offset u v + clock o u = clock o v + n := by
  unfold offset clock at *
  split_ifs at * <;> omega

theorem shift_before (uv : clock o u < clock o v) (vw : clock o v < clock o w) :
    clock w u < clock w v :=
  clock_lt_of_between ((between_clock o).mpr (.inr (.inl ⟨uv,vw⟩)))

theorem shift_across (wu : clock o w ≤ clock o u) (vw : clock o v < clock o w) :
    clock w u < clock w v := by
  have := advance wu
  have := wrap vw
  have lt : clock o u < clock o v + n := by unfold clock; split_ifs <;> omega
  unfold offset at *
  omega

theorem LeftOrder.before (p : LeftOrder o d b) (id : i ≤ d) :
    clock o b.spare < clock o (b.rail i) := by
  rcases id.eq_or_lt with rfl|e
  · exact p.spare.trans p.outer
  exact p.spare.trans (p.outer.trans (p.rail i _ e le_rfl))

theorem RightOrder.after (p : RightOrder o d b) (id : i ≤ d) :
    clock o (b.rail i) < clock o b.spare := by
  rcases id.eq_or_lt with rfl|e
  · exact p.outer.trans p.spare
  exact (p.rail i _ e le_rfl).trans (p.outer.trans p.spare)

theorem LeftOrder.bound (p : LeftOrder o d b) :
    clock o b.spare < clock o b.inner :=
  (p.before (Nat.zero_le _)).trans p.inner

theorem RightOrder.bound (p : RightOrder o d b) :
    clock o b.inner < clock o b.spare :=
  p.inner.trans (p.after (Nat.zero_le _))

theorem LeftOrder.recut (p : LeftOrder o d b) : LeftOrder b.spare d b :=
  ⟨clock_rotate le_rfl p.spare,clock_rotate p.spare.le p.outer,
    clock_rotate (p.before (Nat.zero_le _)).le p.inner,
    fun i j ij jd => clock_rotate (p.before jd).le (p.rail i j ij jd)⟩

theorem RightOrder.recut (p : RightOrder o d b) (h : clock o b.spare < clock o u) :
    RightOrder u d b :=
  ⟨shift_before p.spare h,shift_before p.outer (p.spare.trans h),
    shift_before p.inner ((p.after (Nat.zero_le _)).trans h),
    fun i j ij jd => shift_before (p.rail i j ij jd) ((p.after jd).trans h)⟩

theorem clock_le (t : offset o u ≤ offset o v) : clock o u ≤ clock o v :=
  le_of_not_gt fun e => (offset_mono _ e).not_ge t

theorem spare_disjoint {l j k i : Fin n} (li : clock o l < clock o i)
    (jk : clock o j < clock o k) :
    Disjoint (closed o i j) (closed k k l) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨ix,xj⟩ ⟨_,xl⟩
  exact (offset_mono _ (shift_before (li.trans_le (clock_le ix))
    ((clock_le xj).trans_lt jk))).not_ge xl

#print axioms advance
#print axioms wrap
#print axioms shift_before
#print axioms shift_across
#print axioms LeftOrder.before
#print axioms RightOrder.after
#print axioms LeftOrder.bound
#print axioms RightOrder.bound
#print axioms LeftOrder.recut
#print axioms RightOrder.recut
#print axioms clock_le
#print axioms spare_disjoint
end GNRS.Flat.Channel.Fan
