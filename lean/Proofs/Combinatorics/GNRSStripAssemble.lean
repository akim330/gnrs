import Proofs.Combinatorics.GNRSStripPositions

/-!
# Realizing a guarded window in the marked transaction

Choose the prescribed two interior bars as the initial cuts, and
the four outer core bars on either side as guards. All necessary
orders follow from the labels of the window and hold at arbitrary
numbers of extra vertices between the transaction pins.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Ear Set List

variable {V : Type*} {G : SimpleGraph V} {S R : Set V} {p w h k n : ℕ}
    {M : Belt G S p w h k} {m : Marks M R} {a b : ℕ} {i : Fin n}
    {U : Blocks w n} {d : Corners V}

namespace Label
variable (z : Position U i a b) (l : Label m (U.left i-1) a b (U.right i+1) d)
include l

lemma inside : nodes d.rim ⊆ M.markedArea U i := by
  rw [rotated_nodes l.rim]
  intro v mem
  obtain ⟨_,j,hl,hr,p⟩ := (m.mem_rim l.order.2.2.2).mp mem
  exact M.in_marked U i hl (by omega) p

lemma seeds {j : ℕ} (lo : U.left i-1 ≤ j) (hi : j ≤ U.right i+1) :
    Thread G (M.markedArea U i) (nodes d.rim) (m.pin true j) (m.pin false j)
      (nodes (m.bar j)) := by
  have stop := U.stop i
  have jw : j < w := by omega
  have point (s : Bool) : m.pin s j ∈ nodes d.rim := by
    rw [rotated_nodes l.rim]
    exact (m.mem_rim l.order.2.2.2).mpr ⟨m.old _ jw (m.point s jw),j,lo,by omega,m.pin_mem s jw⟩
  have p := m.pins jw
  refine ⟨(m.sub jw).trans (M.in_marked U i lo hi),p.conn,p.start,p.finish,
    point _,point _,m.pin_ne jw,?_⟩
  intro x t h
  rw [rotated_nodes l.rim] at h
  exact m.trim jw _ t ((m.mem_rim l.order.2.2.2).mp h).1

include z in
lemma guard_order (s : Bool) (j : Fin 4) :
    ∃ u ∈ m.guards U i (s,j), ∃ v ∈ m.guards U i (s,j),
      ∃ x ∈ M.fringe U i s, [u,x,v] <+ d.tip s := by
  have lim := z.limits
  have bar := m.pins (z.post_bound (s,j)).2.2.1
  cases s
  · exact ⟨_,bar.finish,_,bar.start,_,m.pin_mem true (by omega : U.left i-1 < w),
      l.left _ (z.lefts j).1 (z.lefts j).2⟩
  exact ⟨_,bar.start,_,bar.finish,_,m.pin_mem true (by omega : U.right i+1 < w),
    l.right _ (z.rights j).1 (z.rights j).2⟩

include z

lemma brackets (j : Bool × Fin 4) :
    m.pin true (U.post i j) ∈ nodes d.W ∪ nodes d.N ∧
    m.pin false (U.post i j) ∈ nodes d.W ∪ nodes d.N := by
  obtain ⟨s,j⟩ := j
  cases s
  · have t := l.left _ (z.lefts j).1 (z.lefts j).2
    exact ⟨.inr (t.subset (by simp)),.inr (t.subset (by simp))⟩
  have t := l.right _ (z.rights j).1 (z.rights j).2
  exact ⟨.inl (t.subset (by simp)),.inl (t.subset (by simp))⟩

lemma wall : Wall G (M.markedArea U i) d (m.guards U i) (nodes (m.bar b)) (nodes (m.bar a)) := by
  have lim := z.limits
  refine ⟨?_,?_,?_,?_,m.bar_dis (by omega) (by omega) (by omega),m.guard_bound z,?_,?_,?_⟩
  · have t := l.right _ (z.rights 0).1 (z.rights 0).2
    exact List.ne_nil_of_mem (t.subset (by simp : m.pin true (U.right i+1) ∈ [_,_,_]))
  · have t := l.left _ (z.lefts 0).1 (z.lefts 0).2
    exact List.ne_nil_of_mem (t.subset (by simp : m.pin true (U.left i-1) ∈ [_,_,_]))
  · rw [l.b,l.c]
    exact l.seeds (by omega) (by omega)
  · rw [l.low,l.a]
    exact (l.seeds (j := a) (by omega) (by omega)).symm
  · intro j
    exact ⟨_,(l.brackets z j).1,_,(l.brackets z j).2,_,m.pins (z.post_bound j).2.2.1,rfl⟩
  · intro j
    exact m.bar_dis (z.post_bound j).2.2.1 (by omega) (z.post_bound j).2.2.2.2
  intro j
  exact m.bar_dis (z.post_bound j).2.2.1 (by omega) (z.post_bound j).2.2.2.1

theorem window :
    M.Window U i d (m.guards U i) (nodes (m.bar b)) (nodes (m.bar a)) := by
  have lim := z.limits
  refine ⟨l.rim.nodup_iff.mpr (m.rim_nd _ l.order.2.2.2),l.inside,?_,l.wall z,
    m.guard_separate z,m.guard_off z,l.guard_order z⟩
  intro x hx
  obtain ⟨_,j,lo,hi,c⟩ := (m.mem_rim (show b+1 ≤ w by omega)).mp (l.mid hx)
  exact M.core_cell U (by omega) (by omega) c

end Label
#print axioms Label.inside
#print axioms Label.seeds
#print axioms Label.guard_order
#print axioms Label.brackets
#print axioms Label.wall
#print axioms Label.window
end GNRS.Strip
