import Proofs.Combinatorics.GNRSOpeningTrace

/-!
# Routes confined between two bars

Assume that nothing was deleted. A route which avoids the bars t and t'
of a planar strip and meets a connected piece of the strip between them
has all its ends between these bars. Outside the strip there is only one
way around, a single edge of the protected ring, and that edge would
separate the columns at the ends of a bar.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Column Depth Depth.Surface Round Flat Steiner Bend
open Splitting

universe u
variable {V : Type u} [Fintype V] {G E : SimpleGraph V} {M : List V} {T Z W K : Set V}
  {n d c k room : ℕ} {a : Active E T Z M n d} {D : Column.Rotation a.P}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}

omit [Fintype V] in
/-- With no deletion the kept part of a connected set is connected in
the compressed cell. -/
theorem kept_conn {A : Set V} (sub : A ⊆ T) (con : ((internal E T).induce A).Connected)
    (meet : (A ∩ K).Nonempty) : ((pressed E T ∅ K).induce (A ∩ K)).Connected := by
  have := Ear.project sub con meet
  refine this.mono fun x y e => ?_
  have e : (torso (internal E T) (T \ K)).Adj x y := e
  exact ⟨by simpa using e,x.2.2,y.2.2⟩

namespace Extract
variable (x : Extract a h W K true k room)

/-- An edge of a kept route from the strip leads to the strip, or it
starts on one of the two fronts, or it joins two gates. -/
theorem route_step (u : a.Cuts D) (ok : Narrow G E T Z) (hc : 1 ≤ c) (cd : c < d)
    {p : Chord n} (hp : p ∈ x.N) {y z : V} (hy : y ∈ x.rung.T) (zb : z ∈ x.B p)
    (e : (pressed E T W K).Adj y z) :
    (inner h.rest T W K h.society).Adj y z ∧
      (z ∈ x.rung.T ∨ y ∈ x.rung.box.fronts x.rung.X x.rung.Y) ∨ h.closed.Adj y z := by
  have hs : z ∈ h.society := by
    rcases (x.routes.route p hp).sub zb with m | ⟨i,rfl⟩
    · exact h.society_iff.mpr (.inl m)
    exact h.in_society (a.U.stop_rim hc cd.le i)
  rcases Active.Cuts.split_edge u x.trim ok hc cd x.core (x.rung.sub hy).2 hs e with q | q
  · refine .inl ⟨q,?_⟩
    by_cases m : z ∈ x.rung.T
    · exact .inl m
    exact .inr (x.rung.exit y hy z ⟨⟨e.2.2,hs⟩,m⟩ q)
  exact .inr q

/-- All ends of the route lie between the two bars. -/
theorem confined (del : W = ∅) (u : a.Cuts D) (o : Oriented a.U c h) (ok : Narrow G E T Z)
    (hc : 1 ≤ c) (cd : c < d) {t t' : ℕ} (lt : x.l < t) (tt : t < t') (tr : t' < x.l+k+1)
    (ht : t < x.w) (ht' : t' < x.w)
    (Q : Location (x.rung.box.box x.rung.X x.rung.Y) (x.pin true t) (x.pin false t))
    (Q' : Location (x.rung.box.box x.rung.X x.rung.Y) (x.pin true t') (x.pin false t'))
    {p : Chord n} (hp : p ∈ x.N) (off : Disjoint (x.B p) (x.bar t))
    (off' : Disjoint (x.B p) (x.bar t')) {J : Set V} (Js : J ⊆ x.rung.T)
    (Jc : ((inner h.rest T W K h.society).induce J).Connected)
    (Jt : Disjoint J (x.bar t)) (Jt' : Disjoint J (x.bar t'))
    (Jr : (J ∩ nodes Q.rightArc).Nonempty) (Jl : (J ∩ nodes Q'.leftArc).Nonempty)
    (hit : (x.B p ∩ J).Nonempty) {i : Fin n} (hi : i ∈ p) : x.Mid t t' ht ht' i := by
  obtain ⟨v,vb,vj⟩ := hit
  have rt := x.routes.route p hp
  have TK : x.rung.T ⊆ K := fun _ m => (x.rung.sub m).1
  have BT : x.B p ⊆ T :=
    a.route_cell hc cd.le h x.crooked.toMatching x.routes hp
  let X := x.B p ∩ K
  have Xc : ((pressed E T W K).induce X).Connected := by
    have := kept_conn (K := K) BT rt.conn ⟨v,vb,TK (Js vj)⟩
    rwa [del]
  set P := inner h.rest T W K h.society with hP
  let Y := part P (X ∩ x.rung.T) v
  have vX : v ∈ X ∩ x.rung.T := ⟨⟨vb,TK (Js vj)⟩,Js vj⟩
  have vY : v ∈ Y := mem_part P vX
  have Ys : Y ⊆ X ∩ x.rung.T := part_sub _ _ _
  have Yc : (P.induce Y).Connected := part_connected P vX
  have join : (P.induce (Y ∪ J)).Connected :=
    induce_union_connected Yc.preconnected Jc.preconnected ⟨v,vY,vj⟩
  have Us : Y ∪ J ⊆ x.rung.T := Set.union_subset (fun _ m => (Ys m).2) Js
  have Yo : Disjoint (Y ∪ J) (x.bar t) :=
    Set.disjoint_union_left.mpr ⟨off.mono_left fun _ m => (Ys m).1.1,Jt⟩
  have Yo' : Disjoint (Y ∪ J) (x.bar t') :=
    Set.disjoint_union_left.mpr ⟨off'.mono_left fun _ m => (Ys m).1.1,Jt'⟩
  -- The part of the route in the strip reaches neither outer arc.
  have left : ∀ z ∈ Y, z ∉ Q.leftArc := fun z m k => no_pass x.rung.ladder lt (tt.trans tr) Q
    Us join Yo ⟨z,.inl m,k⟩ (Jr.mono (Set.inter_subset_inter_left _ Set.subset_union_right))
  have right : ∀ z ∈ Y, z ∉ Q'.rightArc := fun z m k => no_pass x.rung.ladder (lt.trans tt) tr Q'
    Us join Yo' (Jl.mono (Set.inter_subset_inter_left _ Set.subset_union_right)) ⟨z,.inl m,k⟩
  have mid {j : Fin n} (m : a.U.stop (c-1) j ∈ Y) : x.Mid t t' ht ht' j :=
    x.mid_of_gate hc cd lt tt tr ht ht' Q Q' (Ys m).2 (left _ m) (right _ m)
  by_contra bad
  have gK (j : Fin n) : a.U.stop (c-1) j ∈ h.core := h.rim (a.U.stop_rim hc cd.le j)
  have gate {z : V} (m : z ∈ x.B p) (q : z ∈ h.core) : ∃ j, a.U.stop (c-1) j = z ∧ j ∈ p := by
    rcases rt.sub m with m' | ⟨j,rfl⟩
    · exact (m' q).elim
    exact ⟨j,rfl,(rt.ends j).mp m⟩
  have all : X ⊆ Y := by
    refine stay Xc vX.1 vY fun y _ hy z hz e => ?_
    rcases x.route_step u ok hc cd hp (Ys hy).2 hz.1 e with ⟨q,m | m⟩ | q
    · exact part_closed hy ⟨hz,m⟩ q
    · rcases m with m | m
      · exact (right y hy (Q'.right_flank m)).elim
      exact (left y hy (Q.left_flank m)).elim
    -- An edge of the ring joins both ends of p.
    obtain ⟨α,rfl,hα⟩ := gate (Ys hy).1.1 (h.assigned q)
    obtain ⟨β,rfl,hβ⟩ := gate hz.1 (h.assigned q.symm)
    have ne : α ≠ β := by
      rintro rfl
      exact q.ne rfl
    have iβ : i = β := by
      have two := x.crooked.two p hp
      obtain ⟨r,s,_,rfl⟩ := Finset.card_eq_two.mp two
      have iα : i ≠ α := by
        rintro rfl
        exact bad (mid hy)
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi hα hβ
      rcases hi with rfl|rfl <;> rcases hα with rfl|rfl <;> rcases hβ with rfl|rfl <;>
        first | rfl | exact absurd rfl iα | exact absurd rfl ne
    subst iβ
    have th := x.rung.ladder.thread t lt (tt.trans tr)
    have th' := x.rung.ladder.thread t' (lt.trans tt) tr
    have n1 : α ≠ x.left t ht := by
      rintro rfl
      exact Set.disjoint_left.mp off (Ys hy).1.1 (x.pin_left ht ▸ th.left)
    have n2 : α ≠ x.right t ht := by
      rintro rfl
      exact Set.disjoint_left.mp off (Ys hy).1.1 (x.pin_right ht ▸ th.right)
    have n3 : α ≠ x.left t' ht' := by
      rintro rfl
      exact Set.disjoint_left.mp off' (Ys hy).1.1 (x.pin_left ht' ▸ th'.left)
    have n4 : α ≠ x.right t' ht' := by
      rintro rfl
      exact Set.disjoint_left.mp off' (Ys hy).1.1 (x.pin_right ht' ▸ th'.right)
    have inj {r s : Fin n} (l : r ≠ s) : clock x.o r ≠ clock x.o s :=
      fun e => l (clock_injective x.o e)
    have := inj n1
    have := inj n2
    have := inj n3
    have := inj n4
    simp only [Mid,not_or,not_and_or,not_le] at bad
    rcases mid hy with ⟨l,r⟩ | ⟨l,r⟩
    · refine (no_chord u.nest o hc cd x.o (i := x.left t ht) (j := x.left t' ht')
        ?_ ?_ ?_ q).elim <;> simp only [offset_iff] <;> omega
    refine (no_chord u.nest o hc cd x.o (i := x.right t' ht') (j := x.right t ht)
      ?_ ?_ ?_ q).elim <;> simp only [offset_iff] <;> omega
  exact bad (mid (all ⟨(rt.ends i).mpr hi,x.core (gK i)⟩))

end Extract

#print axioms kept_conn
#print axioms Extract.route_step
#print axioms Extract.confined
end GNRS.Tiles
