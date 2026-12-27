import Proofs.Combinatorics.GNRSOpeningChord
import Proofs.Combinatorics.GNRSGluingCollar
import Proofs.Combinatorics.GNRSLiftTail

/-!
# Routes beside a planar strip

Assume that nothing was deleted. A route of the transaction with an end
off the part of the strip between bars t and t' cannot enter any
connected piece of the strip which is separated from the outside by
these two bars. Otherwise the part of the route inside the strip would
reach the side of the strip, or an end of the route off this part. It
would then cross one of the two bars. A single edge of the protected
ring is excluded separately.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Column Depth Depth.Surface Round Flat Steiner Bend
open GNRS.Strip (Corners)

universe u
variable {V : Type u}

namespace Splitting

/-- Overlapping pairs of a simple list. -/
theorem pair_join {L : List V} {p q r : V} (nd : L.Nodup) (a : [p,q] <+ L) (b : [q,r] <+ L) :
    [p,q,r] <+ L := by
  obtain ⟨A,B,rfl⟩ := append_of_mem (a.subset (by simp : q ∈ [p,q]))
  have hp : p ∈ A := Ear.before_split nd a
  have hr : r ∈ B := Ear.after_split nd b
  exact (singleton_sublist.mpr hp).append ((singleton_sublist.mpr hr).cons_cons q)

/-- A connected set of the strip off bar t stays on one side of it. -/
theorem no_pass {G : SimpleGraph V} {S X : Set V} {d : Corners V} {l r t : ℕ}
    {pin : Bool → ℕ → V} {bar : ℕ → Set V} (h : Ladder G S d l r pin bar)
    (lt : l < t) (tr : t < r) (Q : Location d (pin true t) (pin false t)) (sub : X ⊆ S)
    (con : (G.induce X).Connected) (off : Disjoint X (bar t))
    (left : (X ∩ nodes Q.leftArc).Nonempty) (right : (X ∩ nodes Q.rightArc).Nonempty) :
    False := by
  obtain ⟨u,hu,lu⟩ := left
  obtain ⟨v,hv,rv⟩ := right
  have th := h.thread t lt tr
  refine h.frame.clear.rotated Q.rotation (a := pin true t) (b := v) (c := pin false t) (d := u)
    ?_ ⟨bar t,X,th.sub,sub,th.conn,con,off.symm,th.left,th.right,hv,hu⟩
  exact ((singleton_sublist.mpr rv).append ((singleton_sublist.mpr lu).cons_cons _)).cons_cons _

end Splitting
open Splitting

variable [Fintype V] {G E : SimpleGraph V} {M : List V} {T Z W K : Set V} {n d c k room : ℕ}
  {a : Active E T Z M n d} {D : Column.Rotation a.P}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}

/-- An edge of the compressed cell between vertices inside row c is an
edge of the compressed society or an edge of the closed disk. -/
theorem Active.Cuts.split_edge (u : a.Cuts D) (tr : Shrink E T W K) (ok : Narrow G E T Z)
    (hc : 0 < c) (cd : c < d) (core : h.core ⊆ K) {x y : V} (hx : x ∈ h.society)
    (hy : y ∈ h.society) (e : (pressed E T W K).Adj x y) :
    (inner h.rest T W K h.society).Adj x y ∨ h.closed.Adj x y := by
  rcases (u.pressed_collar tr ok hc cd h core).edges x e.2.1 y e.2.2 e with p | p
  · rcases (h.sheet_adj a.robust).mp p with q | q
    · exact .inr q
    have g := h.sheet_edge a.robust p
    have r : h.rest.Adj x y := by
      refine ⟨⟨g,fun m => ?_⟩,Set.disjoint_left.mp h.flat.clean (h.rim q.left).1,
        Set.disjoint_left.mp h.flat.clean (h.rim q.right).1⟩
      have := h.index.border h.cycle q
      have := m.1.2
      have := h.nz
      omega
    exact .inl ⟨torso_edge _ ⟨r,⟨⟨g.2.1,hx⟩,Set.disjoint_left.mp tr.off e.2.1⟩,
      ⟨⟨g.2.2,hy⟩,Set.disjoint_left.mp tr.off e.2.2⟩⟩,⟨e.2.1,hx⟩,⟨e.2.2,hy⟩⟩
  exact .inl p.2.2

namespace Extract

variable (x : Extract a h W K true k room)

/-- The columns at the two ends of the row with number j. -/
def left (j : ℕ) (hj : j < x.w) : Fin n := x.row.x ⟨j,hj⟩
def right (j : ℕ) (hj : j < x.w) : Fin n := x.row.y ⟨j,hj⟩

theorem pin_left {j : ℕ} (hj : j < x.w) : x.pin true j = a.U.stop (c-1) (x.left j hj) :=
  x.upper.eq ⟨j,hj⟩
theorem pin_right {j : ℕ} (hj : j < x.w) : x.pin false j = a.U.stop (c-1) (x.right j hj) :=
  x.lower.eq ⟨j,hj⟩

theorem left_mono {i j : ℕ} (hi : i < x.w) (hj : j < x.w) (ij : i < j) :
    clock x.o (x.left i hi) < clock x.o (x.left j hj) := x.row.first (Fin.mk_lt_mk.mpr ij)
theorem right_anti {i j : ℕ} (hi : i < x.w) (hj : j < x.w) (ij : i < j) :
    clock x.o (x.right j hj) < clock x.o (x.right i hi) := by
  have s : StrictAnti (clock x.o ∘ x.row.y) := x.sorted
  exact s (Fin.mk_lt_mk.mpr ij)
theorem left_right {i j : ℕ} (hi : i < x.w) (hj : j < x.w) :
    clock x.o (x.left i hi) < clock x.o (x.right j hj) := x.row.apart _ _

/-- The boundary of the whole strip and its two gaps. -/
abbrev ring : List V := Depth.Strip.four x.rung.box.a x.rung.box.U x.rung.box.b x.A
  x.rung.box.c x.rung.box.O x.rung.box.r x.A'

theorem same : Same (a.U.wheel c).rim x.ring := x.order

omit [Fintype V] in
theorem gate_block (hc : 1 ≤ c) (cd : c < d) (i : Fin n) :
    a.U.stop (c-1) i ∈ (a.U.wheel c).block i := a.U.stop_block hc cd.le i

theorem upper_sub : x.rung.box.U <+ x.ring :=
  ((List.sublist_append_left ..).trans (List.Sublist.refl _)).cons _

theorem lower_sub : x.rung.box.O <+ x.ring := by
  unfold ring Depth.Strip.four
  refine (List.Sublist.cons _ ?_)
  refine sublist_append_of_sublist_right (.cons _ ?_)
  exact sublist_append_of_sublist_right (.cons _ (List.sublist_append_left ..))

/-- The rim and the boundary of the strip run in the same direction. -/
theorem forward (hc : 1 ≤ c) (cd : c < d) (hk : 2 ≤ k) : (a.U.wheel c).rim ~r x.ring := by
  refine x.same.resolve_right fun back => ?_
  have last := x.last
  have l1 : x.l+1 < x.w := by omega
  have l2 : x.l+2 < x.w := by omega
  have top := x.rung.ladder.asc (x.l+1) (x.l+2) (by omega) (by omega) (by omega)
  have bot := x.rung.ladder.low (x.l+1) (by omega) (by omega)
  have s : [x.pin true (x.l+1),x.pin true (x.l+2),x.pin false (x.l+1)] <+ x.ring := by
    have t : [x.pin true (x.l+1),x.pin true (x.l+2)] ++ [x.pin false (x.l+1)] <+
        x.rung.box.U ++ (x.rung.box.b :: (x.A ++ x.rung.box.c :: (x.rung.box.O ++
          x.rung.box.r :: x.A'))) := by
      refine top.append (singleton_sublist.mpr ?_)
      have : x.pin false (x.l+1) ∈ x.rung.box.O := bot
      simp [this]
    exact t.cons _
  have rot := List.isRotated_reverse_comm_iff.mp back
  have o := wheel_order (a.U.wheel c) x.o rot (by simpa using s.reverse)
    (x.pin_right l1 ▸ gate_block hc cd _) (x.pin_left l2 ▸ gate_block hc cd _)
    (x.pin_left l1 ▸ gate_block hc cd _)
  have p := x.left_mono l1 l2 (by omega)
  have q := x.left_right l2 l1
  have ne {i j : Fin n} (e : clock x.o i ≠ clock x.o j) : i ≠ j := fun q => e (congrArg _ q)
  have o := o (ne q.ne') (ne p.ne') (ne (p.trans q).ne')
  simp only [offset_iff] at o
  omega

/-- The column lies between the ends of the bars t and t'. -/
def Mid (t t' : ℕ) (ht : t < x.w) (ht' : t' < x.w) (i : Fin n) : Prop :=
  (clock x.o (x.left t ht) ≤ clock x.o i ∧ clock x.o i ≤ clock x.o (x.left t' ht')) ∨
  (clock x.o (x.right t' ht') ≤ clock x.o i ∧ clock x.o i ≤ clock x.o (x.right t ht))

/-- A gate on the strip, neither before bar t nor after bar t', lies
between these bars. -/
theorem mid_of_gate (hc : 1 ≤ c) (cd : c < d) {t t' : ℕ} (lt : x.l < t) (tt : t < t')
    (tr : t' < x.l+k+1) (ht : t < x.w) (ht' : t' < x.w)
    (Q : Location (x.rung.box.box x.rung.X x.rung.Y) (x.pin true t) (x.pin false t))
    (Q' : Location (x.rung.box.box x.rung.X x.rung.Y) (x.pin true t') (x.pin false t'))
    {i : Fin n} (m : a.U.stop (c-1) i ∈ x.rung.T) (off : a.U.stop (c-1) i ∉ Q.leftArc)
    (off' : a.U.stop (c-1) i ∉ Q'.rightArc) : x.Mid t t' ht ht' i := by
  have rot := x.forward hc cd (by omega)
  have nd := rot.nodup_iff.mp (a.U.wheel c).neat
  have onto := gate_block (a := a) hc cd
  have inj {i j : Fin n} (e : a.U.stop (c-1) i = a.U.stop (c-1) j) : i = j :=
    a.U.inj hc cd.le e
  have ne {i j : Fin n} (e : clock x.o i ≠ clock x.o j) : i ≠ j := fun q => e (congrArg _ q)
  have up : x.rung.box.U = Q.UL ++ x.pin true t :: Q.UR := Q.upper
  have up' : x.rung.box.U = Q'.UL ++ x.pin true t' :: Q'.UR := Q'.upper
  have lo : x.rung.box.O = Q.OR ++ x.pin false t :: Q.OL := Q.lower
  have lo' : x.rung.box.O = Q'.OR ++ x.pin false t' :: Q'.OL := Q'.lower
  have ho := x.left_mono ht ht' tt
  have ro := x.right_anti ht ht' tt
  have on := x.rung.meet.subset ⟨m,(a.U.wheel c).sub i (onto i)⟩
  simp only [Location.leftArc,Location.rightArc,mem_append,mem_cons,not_or,Corners.box] at off off'
  generalize g : a.U.stop (c-1) i = v at on off off'
  have hv : v ∈ (a.U.wheel c).block i := g ▸ onto i
  simp only [Corners.seams,Depth.segment,Set.mem_union,mem_nodes,mem_cons,mem_append,
    not_mem_nil,or_false] at on
  rcases on with (on|on|on)|(on|on|on)
  · exact (off.2.2.2.1 on).elim
  · left
    have p : v = x.pin true t ∨ v ∈ Q.UR := by
      have := on
      rw [up] at this
      simp only [mem_append,mem_cons] at this
      exact this.resolve_left off.2.2.2.2
    have q : v = x.pin true t' ∨ v ∈ Q'.UL := by
      have := on
      rw [up'] at this
      simp only [mem_append,mem_cons] at this
      tauto
    rcases p with p|p
    · have e : i = x.left t ht := inj (by rw [g,p,x.pin_left ht])
      subst e
      exact ⟨le_rfl,ho.le⟩
    rcases q with q|q
    · have e : i = x.left t' ht' := inj (by rw [g,q,x.pin_left ht'])
      subst e
      exact ⟨ho.le,le_rfl⟩
    have s : [x.pin true t,v,x.pin true t'] <+ x.ring := by
      refine (pair_join (nd.sublist x.upper_sub) ?_ ?_).trans x.upper_sub
      · rw [up]
        exact sublist_append_of_sublist_right ((singleton_sublist.mpr p).cons_cons _)
      rw [up']
      exact (singleton_sublist.mpr q).append ((nil_sublist _).cons_cons _)
    have v1 : i ≠ x.left t ht := by
      rintro rfl
      have := nd.sublist x.upper_sub
      rw [up] at this
      exact (nodup_cons.mp (this.sublist (sublist_append_right ..))).1
        (by have z := (x.pin_left ht).trans g; have w := p; rwa [← z] at w)
    have v2 : i ≠ x.left t' ht' := by
      rintro rfl
      have := nd.sublist x.upper_sub
      rw [up'] at this
      exact (nodup_append'.mp this).2.2 q (mem_cons.mpr (.inl ((x.pin_left ht').trans g).symm))
    have o := wheel_order (a.U.wheel c) x.o rot s (x.pin_left ht ▸ onto _) hv
      (x.pin_left ht' ▸ onto _) v1.symm v2 (ne ho.ne)
    simp only [offset_iff] at o
    omega
  · exact (off'.2.1 on).elim
  · exact (off'.2.2.2.1 on).elim
  · right
    have p : v = x.pin false t ∨ v ∈ Q.OR := by
      have := on
      rw [lo] at this
      simp only [mem_append,mem_cons] at this
      tauto
    have q : v = x.pin false t' ∨ v ∈ Q'.OL := by
      have := on
      rw [lo'] at this
      simp only [mem_append,mem_cons] at this
      tauto
    rcases p with p|p
    · have e : i = x.right t ht := inj (by rw [g,p,x.pin_right ht])
      subst e
      exact ⟨ro.le,le_rfl⟩
    rcases q with q|q
    · have e : i = x.right t' ht' := inj (by rw [g,q,x.pin_right ht'])
      subst e
      exact ⟨le_rfl,ro.le⟩
    have s : [x.pin false t',v,x.pin false t] <+ x.ring := by
      refine (pair_join (nd.sublist x.lower_sub) ?_ ?_).trans x.lower_sub
      · rw [lo']
        exact sublist_append_of_sublist_right ((singleton_sublist.mpr q).cons_cons _)
      rw [lo]
      exact (singleton_sublist.mpr p).append ((nil_sublist _).cons_cons _)
    have v1 : i ≠ x.right t' ht' := by
      rintro rfl
      have := nd.sublist x.lower_sub
      rw [lo'] at this
      exact (nodup_cons.mp (this.sublist (sublist_append_right ..))).1
        (by have z := (x.pin_right ht').trans g; have w := q; rwa [← z] at w)
    have v2 : i ≠ x.right t ht := by
      rintro rfl
      have := nd.sublist x.lower_sub
      rw [lo] at this
      exact (nodup_append'.mp this).2.2 p (mem_cons.mpr (.inl ((x.pin_right ht).trans g).symm))
    have o := wheel_order (a.U.wheel c) x.o rot s (x.pin_right ht' ▸ onto _) hv
      (x.pin_right ht ▸ onto _) v1.symm v2 (ne ro.ne)
    simp only [offset_iff] at o
    omega
  exact (off.2.1 on).elim

end Extract

#print axioms no_pass
#print axioms Active.Cuts.split_edge
#print axioms Extract.forward
#print axioms Extract.mid_of_gate
end GNRS.Tiles
