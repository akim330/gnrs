import Proofs.Combinatorics.GNRSChannelRingArc
import Proofs.Combinatorics.GNRSChannelAnnulusArm

/-!
# Rising across an old sector and returning to its gate row

Start on row a, follow the first column to row a+r, cross
the wheel in the chosen direction, and return down the second
column. The flanks omit their final gate so each shared vertex
occurs exactly once. At r = 0 both flanks are empty.
-/

namespace GNRS.Flat.Channel
open SimpleGraph Set Disc List Strip

variable {V : Type*} {G : SimpleGraph V} {n D a r s : ℕ} {o x y : Fin n}
  (U : Channel G n D) {P : List V}

/-- Exact shape of a path along two flanks and one wheel. -/
structure Arch (U : Channel G n D) (o : Fin n) (a r : ℕ) (x y : Fin n) (P : List V) : Prop where
  line : Line G (U.stop (a-1) x) (U.stop (a-1) y) P
  shape : ∃ Q, P = U.track a (a+r) x ++ Q ++ (U.track a (a+r) y).reverse ∧
    Q <:+: (U.wheel (a+r)).run o (offset o x) (offset o y+1) ∧
    (U.wheel (a+r)).run o (offset o x+1) (offset o y) <:+: Q

theorem arch_exists (ha : 1 ≤ a) (rd : a+r ≤ D) (lt : offset o x < offset o y) :
    ∃ P, U.Arch o a r x y P := by
  have hr : 1 ≤ a+r := by omega
  obtain ⟨Q,h,sub,all⟩ := (U.wheel (a+r)).across_blocks o lt
    (U.stop_block hr rd x) (U.stop_block hr rd y)
  have inside : nodes Q ⊆ nodes (U.wheel (a+r)).rim := by
    intro z hz
    obtain ⟨j,_,_,m⟩ := (U.wheel (a+r)).run_mem o (offset_lt o y) (sub.subset hz)
    exact (U.wheel _).sub j m
  have dis (i : Fin n) : Disjoint (nodes (U.track a (a+r) i)) (nodes Q) :=
    (U.column_rim rd i).mono (U.track_sub ha rd i) inside
  have l : Line G (U.stop (a-1) x) (U.stop (a+r-1) y) (U.track a (a+r) x ++ Q) := by
    refine (U.leg_line ha (by omega) rd x).prepend h ?_
    intro z m t
    exact List.mem_singleton.mp ((List.mem_append.mp m).resolve_left fun u =>
      Set.disjoint_left.mp (dis x) u t)
  have e : x ≠ y := fun eq => lt.ne (congrArg (offset o) eq)
  have apart : Disjoint (nodes (U.track a (a+r) x)) (nodes (U.track a (a+r) y)) :=
    (U.columns rd e).mono (U.track_sub ha rd x) (U.track_sub ha rd y)
  have both : Line G (U.stop (a-1) y) (U.stop (a-1) x)
      (U.track a (a+r) y ++ (U.track a (a+r) x ++ Q).reverse) := by
    refine (U.leg_line ha (by omega) rd y).prepend l.reverse ?_
    intro z m t
    refine List.mem_singleton.mp ((List.mem_append.mp m).resolve_left fun u => ?_)
    rcases List.mem_append.mp (List.mem_reverse.mp t) with b|b
    · exact Set.disjoint_left.mp apart b u
    exact Set.disjoint_left.mp (dis y) u b
  exact ⟨_,⟨by simpa using both.reverse,Q,rfl,sub,all⟩⟩

theorem track_base (ha : 1 ≤ a) (rd : a+r ≤ D) (i : Fin n)
    {z : V} (h : z ∈ U.track a (a+r) i) :
    ∃ s ≤ r, z ∈ U.base a i s := by
  obtain ⟨t,l,b,m|m⟩ := U.track_sub ha rd i h
  · refine ⟨t-a,by omega,U.core _ _ _ ?_⟩
    rwa [show a+(t-a) = t by omega]
  refine ⟨t-a+1,by omega,?_⟩
  rw [U.next_row,show a+(t-a) = t by omega]
  exact .inr m

namespace Arch

variable {U} (h : U.Arch o a r x y P)
include h

/-- Each point lies in its own column, or is on the crossing
arc itself. This also controls the incoming radial interiors. -/
theorem locate (ha : 1 ≤ a) (rd : a+r ≤ D) (lt : offset o x < offset o y)
    {z : V} (m : z ∈ P) :
    ∃ s ≤ r, ∃ j, offset o x ≤ offset o j ∧ offset o j ≤ offset o y ∧
      z ∈ U.base a j s ∧ (j = x ∨ j = y ∨ (s = r ∧ z ∈ (U.wheel (a+r)).rim)) := by
  obtain ⟨Q,e,sub,_⟩ := h.shape
  rw [e] at m
  rcases List.mem_append.mp m with b|b
  · rcases List.mem_append.mp b with t|t
    · obtain ⟨s,l,v⟩ := U.track_base ha rd x t
      exact ⟨s,l,x,le_rfl,lt.le,v,.inl rfl⟩
    obtain ⟨j,l,u,v⟩ := (U.wheel (a+r)).run_mem o (offset_lt o y) (sub.subset t)
    exact ⟨r,le_rfl,j,l,by omega,U.core _ _ _ v,
      .inr (.inr ⟨rfl,(U.wheel _).sub _ v⟩)⟩
  obtain ⟨s,l,v⟩ := U.track_base ha rd y (List.mem_reverse.mp b)
  exact ⟨s,l,y,lt.le,le_rfl,v,.inr (.inl rfl)⟩

theorem full : (U.wheel (a+r)).run o (offset o x+1) (offset o y) <:+: P := by
  obtain ⟨Q,e,_,all⟩ := h.shape
  exact all.trans ⟨_,_,e.symm⟩

end Arch

#print axioms arch_exists
#print axioms track_base
#print axioms Arch.locate
#print axioms Arch.full

end GNRS.Flat.Channel
