import Proofs.Combinatorics.GNRSOpeningCrest
import Proofs.Combinatorics.GNRSCappingMeet
import Proofs.Combinatorics.GNRSChannelRingAround
import Proofs.Combinatorics.GNRSOpeningFar

/-!
# The two new rings of a planar strip

Each gap of the strip has its own ring. It consists of the sector over
the gap and of the outer piece of the strip next to it. The columns of
the parent in the gap are the columns of the new channel, starting at
row c. The two rings are disjoint.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Column Depth Depth.Surface Round Flat Flat.Channel Flat.Channel.Fan
open Steiner Bend Strip

universe u
variable {V : Type u} [Fintype V] {E : SimpleGraph V} {M : List V} {T Z W K : Set V}
  {n d c b k room m z δ : ℕ} {a : Active E T Z M n d} {D : Column.Rotation a.P}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel b).rim}

namespace Crest
variable {x : Extract a h W K true k room} {s : Fan.Selection x.w x.l m z (x.l+k+1) δ}
  {F : x.Cut m z} (y : Crest x g s F)

/-- The inner gap, between the last bars. -/
abbrev inGap : Span (y.B₀ ++ x.pin true z :: (F.U₂ ++ x.rung.box.b :: (x.A ++ x.rung.box.c ::
    (F.O₂ ++ x.pin false z :: y.B₁)))) (x.pin true z) x.rung.box.b x.rung.box.c
    (x.pin false z) := ⟨y.B₀,F.U₂,x.A,F.O₂,y.B₁,rfl⟩

/-- The outer gap, between the first bars. -/
abbrev outGap : Span (y.D₀ ++ x.pin false m :: (F.O₀ ++ x.rung.box.r :: (x.A' ++
    x.rung.box.a :: (F.U₀ ++ x.pin true m :: y.D₁)))) (x.pin false m) x.rung.box.r x.rung.box.a
    (x.pin true m) := ⟨y.D₀,F.O₀,x.A',F.U₀,y.D₁,rfl⟩

/-- The four sectors in cyclic order. -/
abbrev top := y.sectors.cut
abbrev into := y.sectors.roll.cut
abbrev low := y.sectors.roll.roll.cut
abbrev out := y.sectors.roll.roll.roll.cut

theorem strip_rim (x : Extract a h W K true k room) :
    h.core ∩ x.rung.T ⊆ nodes (a.U.wheel c).rim :=
  fun _ q => Halo.common h ⟨q.1,(x.rung.sub q.2).2⟩

theorem sector_core {p q r t : V} {I J I' J' P Q : List V}
    (r : (h.sheet a.robust).Cuts (g.sheet a.robust) p q r t I J I' J' P Q)
    (e : (h.sheet a.robust).Split (g.sheet a.robust) r.sheet r.flip.sheet) :
    r.sheet.face ⊆ h.core := by
  rw [← h.sheet_core a.robust]
  exact Sheet.arrows_sub _ _ e.sub

theorem left_seams : F.A ∩ nodes (a.U.wheel c).rim =
    nodes (Depth.segment x.rung.box.a F.U₀ (x.pin true m)) ∪
      nodes (Depth.segment (x.pin false m) F.O₀ x.rung.box.r) := (F.meet x.rung.meet).1
theorem right_seams : F.C ∩ nodes (a.U.wheel c).rim =
    nodes (Depth.segment (x.pin true z) F.U₂ x.rung.box.b) ∪
      nodes (Depth.segment x.rung.box.c F.O₂ (x.pin false z)) := (F.meet x.rung.meet).2.2
theorem middle_seams : F.B ∩ nodes (a.U.wheel c).rim =
    nodes (Depth.segment (x.pin true m) F.U₁ (x.pin true z)) ∪
      nodes (Depth.segment (x.pin false z) F.O₁ (x.pin false m)) := (F.meet x.rung.meet).2.1

theorem apart_gaps : Disjoint
    (y.into.sheet.face ∩ nodes (a.U.wheel c).rim) (y.out.sheet.face ∩ nodes (a.U.wheel c).rim) :=
  (y.sectors.roll.opposite).mono Set.inter_subset_left Set.inter_subset_left

/-- The sector over the inner gap meets the right piece in both sides. -/
theorem into_right : y.into.sheet.face ∩ F.C =
    nodes (Depth.segment x.rung.box.c F.O₂ (x.pin false z)) ∪
      nodes (Depth.segment (x.pin true z) F.U₂ x.rung.box.b) := by
  have o := sector_outer y.into y.sectors.roll.split
  have sub : nodes (Depth.segment (x.pin true z) F.U₂ x.rung.box.b) ∪
      nodes (Depth.segment x.rung.box.c F.O₂ (x.pin false z)) ⊆ y.into.sheet.face := by
    refine Set.Subset.trans ?_ (o.symm.subset.trans Set.inter_subset_left)
    intro v; simp [Depth.segment]; tauto
  rw [Set.union_comm]
  apply Set.Subset.antisymm
  · rintro v ⟨p,q⟩
    exact right_seams.subset ⟨q,strip_rim x ⟨sector_core _ y.sectors.roll.split p,
      F.right_sub q⟩⟩
  exact fun v p => ⟨sub p,(right_seams.symm.subset p).1⟩

theorem out_left : y.out.sheet.face ∩ F.A =
    nodes (Depth.segment x.rung.box.a F.U₀ (x.pin true m)) ∪
      nodes (Depth.segment (x.pin false m) F.O₀ x.rung.box.r) := by
  have o := sector_outer y.out y.sectors.roll.roll.roll.split
  have sub : nodes (Depth.segment x.rung.box.a F.U₀ (x.pin true m)) ∪
      nodes (Depth.segment (x.pin false m) F.O₀ x.rung.box.r) ⊆ y.out.sheet.face := by
    refine Set.Subset.trans ?_ (o.symm.subset.trans Set.inter_subset_left)
    intro v; simp [Depth.segment]; tauto
  apply Set.Subset.antisymm
  · rintro v ⟨p,q⟩
    exact left_seams.subset ⟨q,strip_rim x ⟨sector_core _ y.sectors.roll.roll.roll.split p,
      F.left_sub q⟩⟩
  exact fun v p => ⟨sub p,(left_seams.symm.subset p).1⟩

/-- The left piece is away from the inner gap, and conversely. -/
theorem into_left : Disjoint y.into.sheet.face F.A := by
  rw [Set.disjoint_left]
  intro v p q
  have r := strip_rim x ⟨sector_core _ y.sectors.roll.split p,F.left_sub q⟩
  exact Set.disjoint_left.mp y.apart_gaps ⟨p,r⟩
    ⟨(y.out_left.symm.subset (left_seams.subset ⟨q,r⟩)).1,r⟩

theorem out_right : Disjoint y.out.sheet.face F.C := by
  rw [Set.disjoint_left]
  intro v p q
  have r := strip_rim x ⟨sector_core _ y.sectors.roll.roll.roll.split p,F.right_sub q⟩
  exact Set.disjoint_left.mp y.apart_gaps
    ⟨(y.into_right.symm.subset ((Set.union_comm _ _).subset (right_seams.subset ⟨q,r⟩))).1,r⟩
    ⟨p,r⟩

/-- The far sides of the two gaps, on row b and four half columns. -/
abbrev farIn := farSide a.U c b (x.row.x (s.slot (z-1))) (x.row.y (s.slot (z-1)))
  y.X₂ y.P₂ y.P₃ y.inGap
abbrev farOut := farSide a.U c b (x.row.y (s.slot (m+1))) (x.row.x (s.slot (m+1)))
  y.X₄ y.P₄ y.P₁ y.outGap

/-- The ring over the inner gap. -/
def inGraph : SimpleGraph V := sectorTile y.into ⊔
  tile x.net F.C (Depth.Strip.four x.rung.box.c x.rung.X.reverse x.rung.box.b F.U₂.reverse
    (x.pin true z) F.Q (x.pin false z) F.O₂.reverse)
def inSet : Set V := y.into.sheet.face ∪ F.C
abbrev nearIn (x : Extract a h W K true k room) : List V :=
  Depth.Strip.two x.rung.box.b x.A x.rung.box.c x.rung.X.reverse
abbrev bareIn : List V := Depth.Strip.two (x.pin false z) y.farIn (x.pin true z) F.Q

/-- The ring over the outer gap. -/
def outGraph : SimpleGraph V := sectorTile y.out ⊔
  tile x.net F.A (Depth.Strip.four x.rung.box.a x.rung.Y.reverse x.rung.box.r F.O₀.reverse
    (x.pin false m) F.P.reverse (x.pin true m) F.U₀.reverse)
def outSet : Set V := y.out.sheet.face ∪ F.A
abbrev nearOut (x : Extract a h W K true k room) : List V :=
  Depth.Strip.two x.rung.box.r x.A' x.rung.box.a x.rung.Y.reverse
abbrev bareOut : List V := Depth.Strip.two (x.pin true m) y.farOut (x.pin false m) F.P.reverse

theorem rings_apart : Disjoint y.outSet y.inSet := by
  refine Set.disjoint_union_left.mpr ⟨Set.disjoint_union_right.mpr ⟨?_,y.out_right⟩,
    Set.disjoint_union_right.mpr ⟨y.into_left.symm,F.apart⟩⟩
  exact y.sectors.roll.opposite.symm

/-- What is known about one new ring. The old columns with offsets
l, …, l+width-1 from the cut o are its columns. Its first rows miss the
set X. -/
def RingOver (U : Channel a.P n d) (c δ : ℕ) (H : SimpleGraph V) (S : Set V) (L N : List V)
    (o : Fin n) (l width : ℕ) (X : Set V) : Prop :=
  Ring H S L N ∧ Biconnected H S ∧ ∃ C : Channel H width δ,
    Crossing C S (nodes L) (nodes N) ∧
    C.start = (fun e j => U.start (c+e) (pick o l j)) ∧
    C.stop = (fun e j => U.stop (c+e) (pick o l j)) ∧
    C.mid = (fun e j => U.mid (c+e) (pick o l j)) ∧
    (∀ i ≤ δ, ∀ j, (U.wheel (c+i)).block (pick o l j) <+: (C.wheel i).block j) ∧
    ∀ i < δ, Disjoint (nodes (C.wheel i).rim) X

section Build
variable {width l : ℕ} (u : a.Cuts D) (o : Oriented a.U c h) (v : Oriented a.U b g)
  (hc : 2 ≤ c) (cb : c+δ < b) (bd : b < d) (pos : 0 < δ) (hw : 4 ≤ width)
  {q : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel (c+δ)).rim}
  (w : Oriented a.U (c+δ) q)
include u o hc cb bd pos w

/-- The disk beyond row c+δ misses the strip. -/
theorem deep_off : Disjoint x.rung.T q.core := by
  rw [Set.disjoint_left]
  intro v m r
  have t := w.strict u.nest o (by omega) (by omega : c < c+δ) (by omega) r
  exact t.2 (strip_rim x ⟨t.1,m⟩)

include v hw

theorem inRing (lo : offset x.o (x.row.x (s.slot (x.l+k+1))) < l)
    (hi : l+width ≤ offset x.o (x.row.y (s.slot (x.l+k+1)))) :
    RingOver a.U c δ y.inGraph y.inSet (nearIn x) y.bareIn x.o l width q.core := by
  have zr := s.zr
  have lm := s.lm
  have mz := s.middle
  have fit := v.band_zone u.nest o a.robust (by omega : 1 ≤ c) (by omega : c < b) bd.le
  have opp := s.decreasing a.U (by omega : 1 ≤ c) (by omega : c+δ ≤ d) x.row x.down
  have pr : a.U.stop (c-1) (x.row.x (s.slot (x.l+k+1))) = x.rung.box.b := by
    rw [← s.pin_at x.upper le_rfl]; exact x.rung.b.symm
  have pr' : a.U.stop (c-1) (x.row.y (s.slot (x.l+k+1))) = x.rung.box.c := by
    rw [← s.pin_at x.lower le_rfl]; exact x.rung.c.symm
  have pz : a.U.stop (c-1) (x.row.x (s.slot z)) = x.pin true z :=
    (s.pin_at x.upper (by omega)).symm
  have pz' : a.U.stop (c-1) (x.row.y (s.slot z)) = x.pin false z :=
    (s.pin_at x.lower (by omega)).symm
  obtain ⟨R,safe,ar,bl,st,sp,mi⟩ := start_at opp.first y.into y.inGap y.sectors.roll.split
    fit cb bd.le y.p₂ y.p₃ a.robust pos hw lo hi pz pr pr' pz'
  have right : ∃ J : Traversal x.net F.C x.rung.box.c x.rung.X.reverse x.rung.box.b F.U₂.reverse
      (x.pin true z) F.Q (x.pin false z) F.O₂.reverse δ
      (a.U.stop (c-1) ∘ (s.late x.row.y).rail) (a.U.stop (c-1) ∘ (s.late x.row.x).rail),
      J.Tight := by
    have := s.right_in x.upper x.lower F.right
    rwa [List.reverse_reverse] at this
  obtain ⟨J,tight⟩ := right
  obtain ⟨r,bi,C',cr,e₁,e₂,e₃,e₄⟩ := R.around_two safe J tight y.into_right
    (Nat.add_pos_left x.long _) (by simp [Span.upper])
  refine ⟨r,bi,C',cr,e₁.trans st,e₂.trans sp,e₃.trans mi,fun i hi j => ?_,fun i hi => ?_⟩
  · have q := (e₄ i hi).2 j
    rwa [bl i hi j] at q
  refine Disjoint.mono_left (e₄ i hi.le).1.subset (Set.disjoint_union_left.mpr ?_)
  exact ⟨(ar i hi.le).clear w (by omega) (by omega) (by omega),
    (deep_off (x := x) u o hc cb bd pos w).mono_left ((J.rails.sub i hi.le).trans F.right_sub)⟩

theorem outRing (lo : offset (x.row.y (s.slot (m+1))) (x.row.y (s.slot x.l)) < l)
    (hi : l+width ≤ offset (x.row.y (s.slot (m+1))) (x.row.x (s.slot x.l))) :
    RingOver a.U c δ y.outGraph y.outSet (nearOut x) y.bareOut (x.row.y (s.slot (m+1)))
      l width q.core := by
  have zr := s.zr
  have lm := s.lm
  have mz := s.middle
  have fit := v.band_zone u.nest o a.robust (by omega : 1 ≤ c) (by omega : c < b) bd.le
  have opp := s.decreasing a.U (by omega : 1 ≤ c) (by omega : c+δ ≤ d) x.row x.down
  have pl : a.U.stop (c-1) (x.row.x (s.slot x.l)) = x.rung.box.a := by
    rw [← s.pin_at x.upper (by omega)]; exact x.rung.a.symm
  have pl' : a.U.stop (c-1) (x.row.y (s.slot x.l)) = x.rung.box.r := by
    rw [← s.pin_at x.lower (by omega)]; exact x.rung.r.symm
  have pm : a.U.stop (c-1) (x.row.x (s.slot m)) = x.pin true m :=
    (s.pin_at x.upper (by omega)).symm
  have pm' : a.U.stop (c-1) (x.row.y (s.slot m)) = x.pin false m :=
    (s.pin_at x.lower (by omega)).symm
  obtain ⟨R,safe,ar,bl,st,sp,mi⟩ := start_at opp.second y.out y.outGap
    y.sectors.roll.roll.roll.split fit cb bd.le y.p₄ y.p₁ a.robust pos hw lo hi pm' pl' pl pm
  obtain ⟨J,tight⟩ := s.left_in x.upper x.lower F.left
  obtain ⟨r,bi,C',cr,e₁,e₂,e₃,e₄⟩ := R.around_two safe J tight y.out_left
    (Nat.add_pos_left x.long' _) (by simp [Span.upper])
  refine ⟨r,bi,C',cr,e₁.trans st,e₂.trans sp,e₃.trans mi,fun i hi j => ?_,fun i hi => ?_⟩
  · have q := (e₄ i hi).2 j
    rwa [bl i hi j] at q
  refine Disjoint.mono_left (e₄ i hi.le).1.subset (Set.disjoint_union_left.mpr ?_)
  exact ⟨(ar i hi.le).clear w (by omega) (by omega) (by omega),
    (deep_off (x := x) u o hc cb bd pos w).mono_left ((J.rails.sub i hi.le).trans F.left_sub)⟩

end Build
end Crest

#print axioms Crest.rings_apart
#print axioms Crest.inRing
#print axioms Crest.outRing
end GNRS.Tiles
