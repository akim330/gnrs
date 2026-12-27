import Proofs.Combinatorics.GNRSClosingCrossRoot
import Proofs.Combinatorics.GNRSClosingCrossChord
import Proofs.Combinatorics.GNRSClosingExitRooms
import Proofs.Combinatorics.GNRSPartingInside
import Proofs.Combinatorics.GNRSSurgeryShapeStages

/-!
# Both cells contain a cross if nothing was deleted

Suppose that a planar strip was glued and that no vertex was deleted, so
that the two new cells are separated by themselves. A route of the
transaction with an end off the strip leaves a connected trace in the
compressed society. Together with the parent's columns to the bare rims
the trace is still connected, so it lies in a single cell. Therefore both
ends of the route are on the same side of the strip. By the result on
crooked matchings two routes cross on each side. Their extended traces
form a cross at the bare rim of the cell, and the cell is not free of
crosses.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend Strip

universe u

/-- Four vertices in order on a simple list, from consecutive pairs. -/
theorem four_sublist {V : Type u} {L : List V} {p q r s : V} (nd : L.Nodup)
    (a : List.Sublist [p,q] L) (b : List.Sublist [q,r] L) (c : List.Sublist [r,s] L) :
    List.Sublist [p,q,r,s] L := by
  obtain ⟨A,B,rfl⟩ := List.append_of_mem (a.subset (by simp : q ∈ [p,q]))
  have hp : p ∈ A := Ear.before_split nd a
  have hr : r ∈ B := Ear.after_split nd b
  obtain ⟨B₁,B₂,rfl⟩ := List.append_of_mem hr
  have hs : s ∈ B₂ := by
    have nd' : ((A ++ q :: B₁) ++ r :: B₂).Nodup := by simpa using nd
    exact Ear.after_split nd' (by simpa using c)
  have tail : List.Sublist [r,s] (B₁ ++ r :: B₂) :=
    ((List.singleton_sublist.mpr hs).cons_cons r).trans (List.sublist_append_right ..)
  exact (List.singleton_sublist.mpr hp).append (tail.cons_cons q)

/-- The absence of a cross does not depend on the start or the direction. -/
theorem clear_same {V : Type u} {G : SimpleGraph V} {T : Set V} {L M : List V}
    (h : Clear G T L) (s : Same L M) : Clear G T M :=
  s.elim (fun r => h.rotated r) fun r => h.reverse.rotated r

variable {V : Type u} [Fintype V]
variable {E : SimpleGraph V} {T Z S : Set V} {q m n d : ℕ} {f : Fin q → List V} {i : Fin q}
  {a : Active E T Z (f i) n d} {A : Surface S (Set.range f) m}
  {D : Column.Rotation a.P} {c e : ℕ}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim}
  {W K : Set V} {ℓ n₁ d₁ : ℕ}

omit [Fintype V] in
/-- If nothing is deleted, connected sets of the old cell have connected
traces in the compressed one. -/
theorem Shrink.trace (tr : Shrink E T W K) (none : W = ∅) {B : Set V} (sub : B ⊆ T)
    (conn : ((internal E T).induce B).Connected) (meet : (B ∩ K).Nonempty) :
    ((pressed E T W K).induce (B ∩ K)).Connected := by
  have eq : internal E (T \ W) = internal E T := by rw [none,Set.sdiff_empty]
  refine traced conn meet (fun x hx y hy e => tr.edge hx.2 hy.2 e.1) ?_
  intro x hx y hy ne C sc body
  exact ⟨⟨ne,.inr ⟨C,fun _ m => ⟨sub (sc m).1,(sc m).2⟩,eq.symm ▸ body⟩⟩,hx.2,hy.2⟩

namespace Twin
variable (tw : Twin a A h g W K ℓ n₁ d₁)

/-- An edge of the compressed graph with an end off the new surface
belongs to the common graph. -/
theorem common_edge {x y : V} (hx : x ∈ tw.T₂) (hy : y ∈ tw.T₂)
    (e : (pressed E T W K).Adj x y) (off : x ∉ tw.S' ∨ y ∉ tw.S') : tw.E₂.Adj x y := by
  rcases tw.step.edges x ⟨tw.step.sub hx,id⟩ y ⟨tw.step.sub hy,id⟩ e with s|⟨_,_,k⟩
  · exact (off.elim (fun k => k (tw.surf.first s)) fun k => k (tw.surf.last s)).elim
  exact k

/-- The trace of a route, with the columns from its ends to row o. -/
def carrier (o : ℕ) (p : Chord n) : Set V :=
  (tw.B p ∩ K) ∪ ⋃ x ∈ p, a.U.privatePath c o x

variable {tw} {o : ℕ}

/-- A column piece in the common society, off the surface except for its
end, is connected in the common graph. -/
theorem column_common (co : c < o) (od : o ≤ d) {x : Fin n}
    (sub : a.U.privatePath c o x ⊆ tw.T₂) (off : Disjoint (a.U.column c o x) tw.S') :
    (tw.E₂.induce (a.U.privatePath c o x)).Connected := by
  refine (a.U.private_conn co od x).mono fun s t e => ?_
  have k := a.real e
  refine tw.common_edge (sub s.property) (sub t.property)
    (tw.trim.edge (tw.step.sub (sub s.property)) (tw.step.sub (sub t.property)) k.1) ?_
  rcases s.property with hs|hs
  · rcases t.property with ht|ht
    · exact (k.ne (hs.trans ht.symm)).elim
    exact .inr (Set.disjoint_left.mp off ht)
  exact .inl (Set.disjoint_left.mp off hs)

omit [Fintype V] in
/-- The gate of row c lies on the column piece. -/
theorem gate_mem (hc : 1 ≤ c) (co : c < o) (od : o ≤ d) (x : Fin n) :
    a.U.stop (c-1) x ∈ a.U.privatePath c o x :=
  .inr ⟨c,le_rfl,co,.inl (a.U.stop_block hc (by omega) x)⟩

/-- The extended trace of a route off the strip is connected and lies in
the common society. -/
theorem carrier_conn (none : W = ∅) (hc : 1 ≤ c) (co : c < o) (od : o ≤ d) {p : Chord n}
    (hp : p ∈ tw.N) (kept : tw.B p ∩ K ⊆ tw.T₂ \ tw.S')
    (cols : ∀ x ∈ p, a.U.privatePath c o x ⊆ tw.T₂ ∧ Disjoint (a.U.column c o x) tw.S') :
    tw.carrier o p ⊆ tw.T₂ ∧ (tw.E₂.induce (tw.carrier o p)).Connected := by
  have r := tw.routes.route p hp
  obtain ⟨x₀,hx₀⟩ := Finset.card_pos.mp (show 0 < p.card by rw [tw.crooked.two p hp]; decide)
  have hit {x} (hx : x ∈ p) : a.U.stop (c-1) x ∈ tw.B p ∩ K :=
    ⟨(r.ends x).mpr hx,tw.step.sub ((cols x hx).1 (gate_mem hc co od x))⟩
  -- A route has two different gates, hence it only uses vertices of the cell.
  have cell : tw.B p ⊆ T := fun z hz => Disc.propagate (P := fun z => z ∈ T) r.conn
    (hit hx₀).1 (tw.trim.sub (hit hx₀).2) (fun _ _ _ _ e _ => e.2.2) hz
  have core : (tw.E₂.induce (tw.B p ∩ K)).Connected :=
    (tw.trim.trace none cell r.conn ⟨_,hit hx₀⟩).mono fun s t e =>
      tw.common_edge (kept s.property).1 (kept t.property).1 e (.inl (kept s.property).2)
  have sub : tw.carrier o p ⊆ tw.T₂ := Set.union_subset (fun _ m => (kept m).1)
    (Set.iUnion₂_subset fun x hx => (cols x hx).1)
  refine ⟨sub,Via.gather (.inl (hit hx₀)) fun y hy => ?_⟩
  rcases hy with m|m
  · exact Via.along core Set.subset_union_left (hit hx₀) m
  obtain ⟨x,hx,m⟩ := Set.mem_iUnion₂.mp m
  exact (Via.along core Set.subset_union_left (hit hx₀) (hit hx)).trans
    (Via.along (column_common co od (cols x hx).1 (cols x hx).2)
      ((Set.subset_biUnion_of_mem (u := fun x => a.U.privatePath c o x) hx).trans
        Set.subset_union_right) (gate_mem hc co od x) m)

/-- Different routes have disjoint extended traces. -/
theorem carrier_apart (v : Oriented a.U c h) (hc : 1 ≤ c) (co : c < o) (od : o ≤ d)
    {p p' : Chord n} (hp : p ∈ tw.N) (hp' : p' ∈ tw.N) (ne : p ≠ p') :
    Disjoint (tw.carrier o p) (tw.carrier o p') := by
  have col (x) : a.U.privatePath c o x ⊆ h.core := by
    rintro z (rfl|⟨s,cs,so,m|m⟩)
    · exact v.behind (a.nested D) hc co.le od (a.U.stop_rim (by omega) od x)
    · exact v.behind (a.nested D) hc cs (by omega) ((a.U.wheel s).sub x m)
    exact v.mid_core (a.nested D) hc cs (by omega) x m
  -- A route meets a column only at a common gate.
  have mixed {p p' : Chord n} (hp : p ∈ tw.N) (hp' : p' ∈ tw.N) (ne : p ≠ p') {z : V}
      (hz : z ∈ tw.B p) {x : Fin n} (hx : x ∈ p') (m : z ∈ a.U.privatePath c o x) : False := by
    rcases (tw.routes.route p hp).sub hz with t|⟨j,rfl⟩
    · exact t (col x m)
    have hj := ((tw.routes.route p hp).ends j).mp hz
    have eq : j = x := by
      by_contra no
      exact Set.disjoint_left.mp (a.U.private_dis (by omega) od no) (gate_mem hc co od j) m
    exact ne (tw.crooked.unique hp hp' hj (eq ▸ hx))
  apply Set.disjoint_left.mpr
  rintro z (m|m) (m'|m')
  · exact Set.disjoint_left.mp (tw.routes.disjoint p hp p' hp' ne) m.1 m'.1
  · obtain ⟨x,hx,t⟩ := Set.mem_iUnion₂.mp m'
    exact mixed hp hp' ne m.1 hx t
  · obtain ⟨x,hx,t⟩ := Set.mem_iUnion₂.mp m
    exact mixed hp' hp ne.symm m'.1 hx t
  obtain ⟨x,hx,t⟩ := Set.mem_iUnion₂.mp m
  obtain ⟨y,hy,t'⟩ := Set.mem_iUnion₂.mp m'
  by_cases eq : x = y
  · exact ne (tw.crooked.unique hp hp' hx (eq ▸ hy))
  exact Set.disjoint_left.mp (a.U.private_dis (by omega) od eq) t t'

end Twin

/-- A connected part of the common society which starts on a bare rim
stays in the cell of this rim, if nothing was deleted. -/
theorem Rooms.stay_cell {tw : Twin a A h g W K ℓ n₁ d₁} {X : Set V} {n₂ d₂ : ℕ}
    (v : Rooms tw X n₂ d₂) (none : W ∪ X = ∅)
    (live : ∀ x y, (pressed E T W K).Adj x y → x ∉ Z) {Q : Set V} (sub : Q ⊆ tw.T₂)
    (conn : (tw.E₂.induce Q).Connected) {j : Fin 2} {x : V} (hx : x ∈ Q)
    (rim : x ∈ nodes (tw.r j)) : Q ⊆ v.C j := by
  intro y hy
  refine Disc.propagate (P := fun y => y ∈ v.C j) conn hx
    ((v.meet j).superset rim).2 (fun u hu w hw ad m => ?_) hy
  have k := (tw.place 0).edges ⟨ad.symm,sub hw,sub hu⟩
  have off : w ∉ Z ∪ W ∪ X := by
    rw [Set.union_assoc,none,Set.union_empty]
    exact live _ _ k
  obtain ⟨j',t⟩ := v.home (sub hw) off
  by_cases eq : j = j'
  · exact eq ▸ t
  exact (v.no_edge eq m t ad).elim

/-- S7 without deletions. Neither cell is free of crosses. The numbers of
columns and rows needed do not depend on anything else. -/
theorem Rooms.crosses {t s s' c₀ e₀ : ℕ} {G H : SimpleGraph V} {cell : Fin q → Set V}
    {net : Fin q → SimpleGraph V} {a : Active (net i) (cell i) Z (f i) n d}
    {D : Column.Rotation a.P}
    {h : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel c).rim}
    {g : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel e).rim}
    {tw : Twin a A h g W K ℓ n₁ d₁} {X : Set V} {n₂ d₂ : ℕ} (v : Rooms tw X n₂ d₂)
    (set : Setting t s c₀ e₀ G S Z A cell net i a h g W K H) (none : W ∪ X = ∅)
    (hn : 6 ≤ n₂) (hd : 9 ≤ d₂) (hs : s'+7 ≤ d₂) (j : Fin 2) :
    ¬ (v.act j).Free s' (Nested · 1) := by
  have hW : W = ∅ := (Set.union_empty_iff.mp none).1
  have dead : ∀ x y, (pressed (net i) (cell i) W K).Adj x y → x ∉ Z := by
    intro x y k
    have f := set.base.faith i
    rw [Function.update_self,Function.update_self] at f
    exact fun z => (f x k.2.1 y k.2.2 k).2.1 (.inl z)
  -- Row c is not the first row, as its cut misses the near rim.
  have hc : 1 ≤ c := by
    by_contra no
    obtain rfl : c = 0 := by omega
    obtain ⟨x,hx⟩ := a.crossing.first
    exact (h.near (h.rim hx.2)).2 hx.1
  obtain ⟨o,co,od,R,same,left,right,cols,order⟩ := tw.reach
  -- The two sides, and the list containing the gates of either.
  let Side : Fin 2 → Fin n → Prop := ![Before tw.v tw.band,Amid tw.v tw.band]
  have beside {j x} (m : Side j x) : Before tw.v tw.band x ∨ Amid tw.v tw.band x := by
    revert m
    fin_cases j
    · exact .inl
    exact .inr
  have some {x} (m : Before tw.v tw.band x ∨ Amid tw.v tw.band x) : ∃ j, Side j x :=
    m.elim (fun k => ⟨0,k⟩) fun k => ⟨1,k⟩
  have land {j x} (mark : Marked tw.N x) (m : Side j x) : a.U.stop (o-1) x ∈ R j := by
    revert m
    fin_cases j
    · exact left x mark
    exact right x mark
  have inside {p} (hp : p ∈ tw.N) {x} (hx : x ∈ p) {j} (m : Side j x) :
      tw.carrier o p ⊆ v.C j ∧ (tw.E₂.induce (tw.carrier o p)).Connected := by
    obtain ⟨all,kept⟩ := tw.rest hW p hp x hx (beside m)
    obtain ⟨sub,conn⟩ := Twin.carrier_conn hW hc co od hp kept
      fun y hy => cols y ⟨p,hp,hy⟩ (all y hy)
    refine ⟨v.stay_cell none dead sub conn
      (.inr (Set.mem_iUnion₂.mpr ⟨x,hx,.inl rfl⟩)) ?_,conn⟩
    rw [(same j).vertices]
    exact land ⟨p,hp,hx⟩ m
  have tip {p : Chord n} {x} (hx : x ∈ p) : a.U.stop (o-1) x ∈ tw.carrier o p :=
    .inr (Set.mem_iUnion₂.mpr ⟨x,hx,.inl rfl⟩)
  have keep : ∀ p ∈ tw.N, ∀ x ∈ p, Side j x → ∀ y ∈ p, Side j y := by
    intro p hp x hx m y hy
    obtain ⟨j',m'⟩ := some ((tw.rest hW p hp x hx (beside m)).1 y hy)
    by_cases eq : j = j'
    · exact eq ▸ m'
    exact (Set.disjoint_left.mp (v.rooms_apart eq) ((inside hp hx m).1 (tip hy))
      ((inside hp hy m').1 (tip hy))).elim
  -- Two routes cross on the chosen side.
  obtain ⟨p,p',x,y,z,w,k,on⟩ : ∃ p p' x y z w, Crosses tw.N tw.v p p' x y z w ∧
      ∀ u ∈ [x,y,z,w], Side j u := by
    revert keep
    fin_cases j
    · intro keep
      refine tw.crooked.side_cross (tw.band.chord ⟨0,tw.pos⟩) (tw.band.apart _ _) False
        (fun x => ?_) keep
      exact (before_iff tw.band tw.down tw.pos x).trans (by simp)
    intro keep
    refine tw.crooked.side_cross (tw.band.chord ⟨tw.k-1,by have := tw.pos; omega⟩)
      (tw.band.apart _ _) True (fun x => ?_) keep
    exact (amid_iff tw.band tw.down tw.pos x).trans (by simp)
  have sx := on x (by simp)
  have sy := on y (by simp)
  have sz := on z (by simp)
  have sw := on w (by simp)
  have mx : Marked tw.N x := ⟨p,k.left,k.pa⟩
  have my : Marked tw.N y := ⟨p',k.right,k.qb⟩
  have mz : Marked tw.N z := ⟨p,k.left,k.pc⟩
  have mw : Marked tw.N w := ⟨p',k.right,k.qd⟩
  obtain ⟨ip,cp⟩ := inside k.left k.pa sx
  obtain ⟨iq,cq⟩ := inside k.right k.qb sy
  have simple : (r : Fin 2) → (tw.r r).Nodup := Fin.forall_fin_two.mpr ⟨tw.sep.first,tw.sep.second⟩
  have four := four_sublist ((same j).simple (simple j))
    (order j x y mx my (land mx sx) (land my sy) k.ab)
    (order j y z my mz (land my sy) (land mz sz) k.bc)
    (order j z w mz mw (land mz sz) (land mw sw) k.cd)
  have many := v.many j
  have deep := v.depth j
  refine (v.act j).crossed (by omega) (by omega) (by omega) ?_ fun clear => ?_
  · intro x y e
    rw [Set.union_assoc,none,Set.union_empty]
    exact dead x y ((v.place j).edges e)
  refine clear_same clear (same j) four ⟨tw.carrier o p,tw.carrier o p',ip,iq,
    cp.mono fun s t e => ⟨e,ip s.property,ip t.property⟩,
    cq.mono fun s t e => ⟨e,iq s.property,iq t.property⟩,
    Twin.carrier_apart set.first hc co od k.left k.right k.ne,
    tip k.pa,tip k.pc,tip k.qb,tip k.qd⟩

/-- The same statement for the cells produced by `Parting`. -/
theorem Halves.crosses {t s s' c₀ e₀ : ℕ} {G H : SimpleGraph V} {cell : Fin q → Set V}
    {net : Fin q → SimpleGraph V} {a : Active (net i) (cell i) Z (f i) n d}
    {D : Column.Rotation a.P}
    {h : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel c).rim}
    {g : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel e).rim}
    {tw : Twin a A h g W K ℓ n₁ d₁} {X : Set V} {n₂ d₂ : ℕ} (v : Halves tw X n₂ d₂)
    (set : Setting t s c₀ e₀ G S Z A cell net i a h g W K H) (none : W ∪ X = ∅)
    (hn : 6 ≤ n₂) (hd : 9 ≤ d₂) (hs : s'+7 ≤ d₂) (j : Fin 2) :
    ¬ (v.act j).Free s' (Nested · 1) :=
  v.rooms.crosses set none hn hd hs j

#print axioms four_sublist
#print axioms clear_same
#print axioms Shrink.trace
#print axioms Twin.common_edge
#print axioms Twin.carrier
#print axioms Twin.column_common
#print axioms Twin.carrier_conn
#print axioms Twin.carrier_apart
#print axioms Rooms.stay_cell
#print axioms Rooms.crosses
#print axioms Halves.crosses
end GNRS.Tiles
