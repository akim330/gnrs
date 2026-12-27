import Proofs.Combinatorics.GNRSOpeningRoute

/-!
# Routes off the band

A gate whose column lies strictly between two bars belongs to the strip,
and to both arcs between these bars. It follows that a route with an end
off the band, that is, not between its first and its last bar, has no
end between them. It also misses every connected piece of the strip
which lies between two bars of the band.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Column Depth Depth.Surface Round Flat Flat.Channel Steiner Bend
open Splitting

universe u
variable {V : Type u} [Fintype V] {G E : SimpleGraph V} {M : List V} {T Z W K : Set V}
  {n d c k room : ℕ} {a : Active E T Z M n d} {D : Column.Rotation a.P}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}

namespace Extract
variable (x : Extract a h W K true k room)

/-- The chord carried by bar j. -/
def chord (j : ℕ) (hj : j < x.w) : Chord n := {x.left j hj,x.right j hj}

theorem chord_mem {j : ℕ} (hj : j < x.w) : x.chord j hj ∈ x.N := x.row.chord ⟨j,hj⟩

/-- A gate strictly between two bars on the first side of the strip. -/
theorem gate_left (hc : 1 ≤ c) (cd : c < d) {t t' : ℕ} (lt : x.l < t) (tt : t < t')
    (tr : t' < x.l+k+1) (ht : t < x.w) (ht' : t' < x.w)
    (Q : Location (x.rung.box.box x.rung.X x.rung.Y) (x.pin true t) (x.pin false t))
    (Q' : Location (x.rung.box.box x.rung.X x.rung.Y) (x.pin true t') (x.pin false t'))
    {i : Fin n} (li : clock x.o (x.left t ht) < clock x.o i)
    (ir : clock x.o i < clock x.o (x.left t' ht')) :
    a.U.stop (c-1) i ∈ Q.UR ∧ a.U.stop (c-1) i ∈ Q'.UL := by
  have rot := x.forward hc cd (by omega)
  have wn := (a.U.wheel c).neat
  have nd := rot.nodup_iff.mp wn
  have onto := gate_block (a := a) hc cd
  have up : x.rung.box.U = Q.UL ++ x.pin true t :: Q.UR := Q.upper
  have up' : x.rung.box.U = Q'.UL ++ x.pin true t' :: Q'.UR := Q'.upper
  have un := nd.sublist x.upper_sub
  have m : x.pin true t' ∈ Q.UR := by
    have := x.rung.ladder.asc t t' lt tt tr
    change _ <+ x.rung.box.U at this
    rw [up] at this un
    exact Ear.after_split un this
  obtain ⟨X,Y,e⟩ := append_of_mem m
  have ar := (Arc.four rot).1
  rw [up] at ar
  have ar := ar.parts.2
  rw [e] at ar
  have q := ar.parts.1.between wn ((a.U.wheel c).rotation x.o)
    (marks_three (a.U.wheel c) x.o ((offset_iff ..).mpr li) ((offset_iff ..).mpr ir)
      (x.pin_left ht ▸ onto _) (onto i) (x.pin_left ht' ▸ onto _))
  refine ⟨e ▸ mem_append_left _ q,?_⟩
  have s : x.rung.box.U = (Q.UL ++ x.pin true t :: X) ++ x.pin true t' :: Y := by
    rw [up,e]
    simp
  rw [← (split_unique (s ▸ un) (s.symm.trans up')).1]
  simp [q]

/-- The same on the second side, where the bars occur in reverse order. -/
theorem gate_right (hc : 1 ≤ c) (cd : c < d) {t t' : ℕ} (lt : x.l < t) (tt : t < t')
    (tr : t' < x.l+k+1) (ht : t < x.w) (ht' : t' < x.w)
    (Q : Location (x.rung.box.box x.rung.X x.rung.Y) (x.pin true t) (x.pin false t))
    (Q' : Location (x.rung.box.box x.rung.X x.rung.Y) (x.pin true t') (x.pin false t'))
    {i : Fin n} (li : clock x.o (x.right t' ht') < clock x.o i)
    (ir : clock x.o i < clock x.o (x.right t ht)) :
    a.U.stop (c-1) i ∈ Q.OR ∧ a.U.stop (c-1) i ∈ Q'.OL := by
  have rot := x.forward hc cd (by omega)
  have wn := (a.U.wheel c).neat
  have nd := rot.nodup_iff.mp wn
  have onto := gate_block (a := a) hc cd
  have lo : x.rung.box.O = Q.OR ++ x.pin false t :: Q.OL := Q.lower
  have lo' : x.rung.box.O = Q'.OR ++ x.pin false t' :: Q'.OL := Q'.lower
  have un := nd.sublist x.lower_sub
  have m : x.pin false t ∈ Q'.OL := by
    have := x.rung.ladder.desc t t' lt tt tr
    change _ <+ x.rung.box.O at this
    rw [lo'] at this un
    exact Ear.after_split un this
  obtain ⟨X,Y,e⟩ := append_of_mem m
  have ar := (Arc.four rot).2.2.1
  rw [lo'] at ar
  have ar := ar.parts.2
  rw [e] at ar
  have q := ar.parts.1.between wn ((a.U.wheel c).rotation x.o)
    (marks_three (a.U.wheel c) x.o ((offset_iff ..).mpr li) ((offset_iff ..).mpr ir)
      (x.pin_right ht' ▸ onto _) (onto i) (x.pin_right ht ▸ onto _))
  refine ⟨?_,e ▸ mem_append_left _ q⟩
  have s : x.rung.box.O = (Q'.OR ++ x.pin false t' :: X) ++ x.pin false t :: Y := by
    rw [lo',e]
    simp
  rw [← (split_unique (s ▸ un) (s.symm.trans lo)).1]
  simp [q]

section Off
variable (del : W = ∅) (u : a.Cuts D) (o : Oriented a.U c h) (ok : Narrow G E T Z)
  (hc : 1 ≤ c) (cd : c < d) {t t' : ℕ} (lt : x.l < t) (tt : t < t') (tr : t' < x.l+k+1)
  (ht : t < x.w) (ht' : t' < x.w) {p : Chord n} (hp : p ∈ x.N) {i : Fin n} (hi : i ∈ p)
  (out : ¬ x.Mid t t' ht ht' i)
include out hi hp

/-- Such a route is not one of the two bars. -/
theorem ne_chord (tt : t < t') : p ≠ x.chord t ht ∧ p ≠ x.chord t' ht' := by
  have l := x.left_mono ht ht' tt
  have r := x.right_anti ht ht' tt
  constructor <;> rintro rfl <;>
    simp only [chord,Finset.mem_insert,Finset.mem_singleton] at hi <;>
    rcases hi with rfl | rfl
  · exact out (.inl ⟨le_rfl,l.le⟩)
  · exact out (.inr ⟨r.le,le_rfl⟩)
  · exact out (.inl ⟨l.le,le_rfl⟩)
  exact out (.inr ⟨le_rfl,r.le⟩)

theorem off_bars (lt : x.l < t) (tt : t < t') (tr : t' < x.l+k+1) :
    Disjoint (x.B p) (x.bar t) ∧ Disjoint (x.B p) (x.bar t') := by
  obtain ⟨n₁,n₂⟩ := x.ne_chord ht ht' hp hi out tt
  exact ⟨(x.routes.disjoint _ hp _ (x.chord_mem ht) n₁).mono_right
      (x.trace t ht lt (tt.trans tr)),
    (x.routes.disjoint _ hp _ (x.chord_mem ht') n₂).mono_right (x.trace t' ht' (lt.trans tt) tr)⟩

include del u o ok hc cd lt tt tr

/-- The other end does not lie between the bars either. -/
theorem out_all {j : Fin n} (hj : j ∈ p) : ¬ x.Mid t t' ht ht' j := by
  intro m
  obtain ⟨n₁,n₂⟩ := x.ne_chord ht ht' hp hi out tt
  obtain ⟨o₁,o₂⟩ := x.off_bars ht ht' hp hi out lt tt tr
  -- An end of a bar belongs to only one chord.
  have only {q : Chord n} (hq : q ∈ x.N) (ne : p ≠ q) : j ∉ q := fun m =>
    ne (x.crooked.unique hp hq hj m)
  have a₁ : j ≠ x.left t ht := fun e => only (x.chord_mem ht) n₁ (by simp [chord,e])
  have a₂ : j ≠ x.right t ht := fun e => only (x.chord_mem ht) n₁ (by simp [chord,e])
  have a₃ : j ≠ x.left t' ht' := fun e => only (x.chord_mem ht') n₂ (by simp [chord,e])
  have a₄ : j ≠ x.right t' ht' := fun e => only (x.chord_mem ht') n₂ (by simp [chord,e])
  have inj {r s : Fin n} (l : r ≠ s) : clock x.o r ≠ clock x.o s :=
    fun e => l (clock_injective x.o e)
  have := inj a₁
  have := inj a₂
  have := inj a₃
  have := inj a₄
  obtain ⟨Q⟩ := x.rung.ladder.location lt (tt.trans tr)
  obtain ⟨Q'⟩ := x.rung.ladder.location (lt.trans tt) tr
  have gB : a.U.stop (c-1) j ∈ x.B p := ((x.routes.route p hp).ends j).mpr hj
  have both : a.U.stop (c-1) j ∈ Q.rightArc ∧ a.U.stop (c-1) j ∈ Q'.leftArc ∧
      a.U.stop (c-1) j ∈ x.rung.box.seams := by
    rcases m with ⟨l,r⟩ | ⟨l,r⟩
    · obtain ⟨p,q⟩ := x.gate_left hc cd lt tt tr ht ht' Q Q' (i := j) (by omega) (by omega)
      have : x.rung.box.U = Q.UL ++ x.pin true t :: Q.UR := Q.upper
      refine ⟨by simp [Location.rightArc,p],by simp [Location.leftArc,q],.inl ?_⟩
      simp [Depth.segment,this,p]
    obtain ⟨p,q⟩ := x.gate_right hc cd lt tt tr ht ht' Q Q' (i := j) (by omega) (by omega)
    have : x.rung.box.O = Q.OR ++ x.pin false t :: Q.OL := Q.lower
    refine ⟨by simp [Location.rightArc,p],by simp [Location.leftArc,q],.inr ?_⟩
    simp [Depth.segment,this,p]
  have gT := (x.rung.meet.symm.subset both.2.2).1
  refine out (x.confined del u o ok hc cd lt tt tr ht ht' Q Q' hp o₁ o₂
    (J := {a.U.stop (c-1) j}) (by simpa using gT) ?_ ?_ ?_ ⟨_,rfl,both.1⟩ ⟨_,rfl,both.2.1⟩
    ⟨_,gB,rfl⟩ hi)
  · exact point _ _
  · exact Set.disjoint_singleton_left.mpr (Set.disjoint_left.mp o₁ gB)
  exact Set.disjoint_singleton_left.mpr (Set.disjoint_left.mp o₂ gB)

/-- The middle tile of a division between the two bars is avoided. -/
theorem off_middle {i₀ j₀ : ℕ} (ti : t < i₀) (jt : j₀ < t')
    (S : Division (inner h.rest T W K h.society) x.rung.T (x.rung.box.box x.rung.X x.rung.Y)
      x.l (x.l+k+1) i₀ j₀ x.pin x.bar) : Disjoint (x.B p) S.B := by
  have ij := S.ij
  obtain ⟨o₁,o₂⟩ := x.off_bars ht ht' hp hi out lt tt tr
  obtain ⟨Q⟩ := x.rung.ladder.location lt (tt.trans tr)
  obtain ⟨Q'⟩ := x.rung.ladder.location (lt.trans tt) tr
  have nd : (x.rung.box.box x.rung.X x.rung.Y).U.Nodup := x.rung.ladder.upper_nd
  have up : (x.rung.box.box x.rung.X x.rung.Y).U = Q.UL ++ x.pin true t :: Q.UR := Q.upper
  have up' : (x.rung.box.box x.rung.X x.rung.Y).U = Q'.UL ++ x.pin true t' :: Q'.UR := Q'.upper
  have lo : (x.rung.box.box x.rung.X x.rung.Y).O = Q.OR ++ x.pin false t :: Q.OL := Q.lower
  have lo' : (x.rung.box.box x.rung.X x.rung.Y).O = Q'.OR ++ x.pin false t' :: Q'.OL := Q'.lower
  have od : (x.rung.box.box x.rung.X x.rung.Y).O.Nodup := x.rung.ladder.lower_nd
  have hu : ∀ v, v = x.pin true i₀ ∨ v ∈ S.U₁ ∨ v = x.pin true j₀ → v ∈ Q.UR ∧ v ∈ Q'.UL := by
    intro v m
    have one := x.rung.ladder.asc t i₀ lt ti (ij.trans (jt.trans tr))
    have two := x.rung.ladder.asc j₀ t' (lt.trans (ti.trans ij)) jt tr
    have e := S.upper
    have s₁ : [x.pin true t,v] <+ (x.rung.box.box x.rung.X x.rung.Y).U := by
      rcases m with rfl | m
      · exact one
      rw [e] at one nd ⊢
      have := Ear.before_split nd one
      refine (singleton_sublist.mpr this).append (.cons _ (singleton_sublist.mpr ?_))
      rcases m with m | rfl <;> simp [*]
    have s₂ : [v,x.pin true t'] <+ (x.rung.box.box x.rung.X x.rung.Y).U := by
      rcases or_assoc.mpr m with m | rfl
      · have e' := e.trans (by simp : _ = (S.U₀ ++ x.pin true i₀ :: S.U₁) ++
          x.pin true j₀ :: S.U₂)
        rw [e'] at two nd ⊢
        have := Ear.after_split nd two
        refine (singleton_sublist.mpr ?_).append (.cons _ (singleton_sublist.mpr this))
        rcases m with rfl | m <;> simp [*]
      exact two
    exact ⟨Ear.after_split (up ▸ nd) (up ▸ s₁),Ear.before_split (up' ▸ nd) (up' ▸ s₂)⟩
  have ho : ∀ v, v = x.pin false j₀ ∨ v ∈ S.O₁ ∨ v = x.pin false i₀ → v ∈ Q.OR ∧ v ∈ Q'.OL := by
    intro v m
    have one := x.rung.ladder.desc t i₀ lt ti (ij.trans (jt.trans tr))
    have two := x.rung.ladder.desc j₀ t' (lt.trans (ti.trans ij)) jt tr
    have e := S.lower
    have s₁ : [x.pin false t',v] <+ (x.rung.box.box x.rung.X x.rung.Y).O := by
      rcases m with rfl | m
      · exact two
      rw [e] at two od ⊢
      have := Ear.before_split od two
      refine (singleton_sublist.mpr this).append (.cons _ (singleton_sublist.mpr ?_))
      rcases m with m | rfl <;> simp [*]
    have s₂ : [v,x.pin false t] <+ (x.rung.box.box x.rung.X x.rung.Y).O := by
      rcases or_assoc.mpr m with m | rfl
      · have e' := e.trans (by simp : _ = (S.O₂ ++ x.pin false j₀ :: S.O₁) ++
          x.pin false i₀ :: S.O₀)
        rw [e'] at one od ⊢
        have := Ear.after_split od one
        refine (singleton_sublist.mpr ?_).append (.cons _ (singleton_sublist.mpr this))
        rcases m with rfl | m <;> simp [*]
      exact one
    exact ⟨Ear.before_split (lo ▸ od) (lo ▸ s₂),Ear.after_split (lo' ▸ od) (lo' ▸ s₁)⟩
  -- The tile meets the two outer tiles only in its cuts.
  have miss {s : ℕ} (ls : x.l < s) (sr : s < x.l+k+1) (si : s ≠ i₀) (sj : s ≠ j₀)
      (side : x.bar s ⊆ S.A ∨ x.bar s ⊆ S.C) : Disjoint S.B (x.bar s) := by
    have cut := S.intact ls sr si sj
    rw [Set.disjoint_left]
    intro v b m
    rcases side with q | q
    · exact Set.disjoint_left.mp cut (.inl (S.one.subset ⟨q m,b⟩)) m
    exact Set.disjoint_left.mp cut (.inr (S.two.subset ⟨b,q m⟩)) m
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra ne
  obtain ⟨v,vb,vS⟩ := Set.nonempty_iff_ne_empty.mpr ne
  -- The part of the tile joined to v reaches the rim between the two cuts.
  let J := part (inner h.rest T W K h.society) S.B v
  have Js : J ⊆ S.B := part_sub _ _ _
  obtain ⟨F,pat⟩ := S.middle.patch
  have rim : ∃ y ∈ J, y ∈ Q.rightArc ∧ y ∈ Q'.leftArc := by
    obtain ⟨y,yr,vy⟩ := pat.access v vS
    have pins : x.pin true i₀ ∈ Q.rightArc ∧ x.pin true i₀ ∈ Q'.leftArc := by
      have := hu _ (.inl rfl)
      simp [Location.rightArc,Location.leftArc,this]
    have pins' : x.pin true j₀ ∈ Q.rightArc ∧ x.pin true j₀ ∈ Q'.leftArc := by
      have := hu _ (.inr (.inr rfl))
      simp [Location.rightArc,Location.leftArc,this]
    simp only [Strip.Corners.rim,Depth.Strip.four,mem_nodes,mem_cons,mem_append,
      mem_reverse] at yr
    have up : (y = x.pin true i₀ ∨ y ∈ S.U₁ ∨ y = x.pin true j₀) →
        ∃ y ∈ J, y ∈ Q.rightArc ∧ y ∈ Q'.leftArc := fun m => by
      have := hu _ m
      exact ⟨y,vy,by simp [Location.rightArc,this],by simp [Location.leftArc,this]⟩
    have down : (y = x.pin false j₀ ∨ y ∈ S.O₁ ∨ y = x.pin false i₀) →
        ∃ y ∈ J, y ∈ Q.rightArc ∧ y ∈ Q'.leftArc := fun m => by
      have := ho _ m
      exact ⟨y,vy,by simp [Location.rightArc,this],by simp [Location.leftArc,this]⟩
    have lp : nodes S.leftPath ⊆ S.B := fun _ m => (S.one.symm.subset m).2
    have rp : nodes S.rightPath ⊆ S.B := fun _ m => (S.two.symm.subset m).1
    rcases yr with r | r | r | r | r | r | r | r
    · exact up (.inl r)
    · exact up (.inr (.inl r))
    · exact up (.inr (.inr r))
    · exact ⟨_,vy.trans (Via.along S.right_line.conn rp (by simp [Depth.segment,r])
        (by simp [Depth.segment])),pins'⟩
    · exact down (.inl r)
    · exact down (.inr (.inl r))
    · exact down (.inr (.inr r))
    exact ⟨_,vy.trans (Via.along S.left_line.conn lp (by simp [Depth.segment,r])
      (by simp [Depth.segment])),pins⟩
  obtain ⟨y,yJ,yr,yl⟩ := rim
  exact out (x.confined del u o ok hc cd lt tt tr ht ht' Q Q' hp o₁ o₂ (Js.trans S.middle_sub)
    (part_connected _ vS)
    ((miss lt (tt.trans tr) (by omega) (by omega)
      (.inl (S.left.thread t lt ti).sub)).mono_left Js)
    ((miss (lt.trans tt) tr (by omega) (by omega)
      (.inr (S.right.thread t' jt tr).sub)).mono_left Js)
    ⟨y,yJ,yr⟩ ⟨y,yJ,yl⟩ ⟨v,vb,mem_part _ vS⟩ hi)

end Off
end Extract

#print axioms Extract.gate_left
#print axioms Extract.gate_right
#print axioms Extract.off_bars
#print axioms Extract.out_all
#print axioms Extract.off_middle
end GNRS.Tiles
