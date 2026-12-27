import Proofs.Combinatorics.GNRSOpeningPlace

/-!
# The middle bars are off the common society

A bar strictly between the two spare columns lies inside the middle piece
of the strip. The columns at its ends run through the two short sectors.
All of these belong to the new surface and miss its two rims. So they are
free to serve as arms for both rings.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Column Depth Depth.Surface Round Flat Flat.Channel Flat.Channel.Fan
open Steiner Bend Strip Function

universe u
variable {V : Type u} [Fintype V] {E : SimpleGraph V} {M : List V} {T Z W K : Set V}
  {n d c b e k room m z δ : ℕ} {a : Active E T Z M n d} {D : Column.Rotation a.P}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel b).rim}

namespace Crest
variable {x : Extract a h W K true k room} {s : Fan.Selection x.w x.l m z (x.l+k+1) δ}
  {F : x.Cut m z} (y : Crest x g s F)
  (u : a.Cuts D) (o : Oriented a.U c h) (v : Oriented a.U b g)
  (hc : 2 ≤ c) (cb : c+δ < b) (be : b < e) (ed : e ≤ d)
  (ro : Ring y.outGraph y.outSet (nearOut x) y.bareOut)
  (ri : Ring y.inGraph y.inSet (nearIn x) y.bareIn)
include u o v hc cb be ed ro ri

/-- A column which leaves the strip through the upper short sector. -/
theorem top_free {p q : Fin n} (lo : offset q (x.row.x (s.slot (m+1))) < offset q p)
    (hi : offset q p < offset q (x.row.x (s.slot (z-1)))) :
    Disjoint y.cell (a.U.privatePath c e p) := by
  rw [Set.disjoint_left]
  intro r hr m₁
  have fit := v.band_zone u.nest o a.robust (by omega : 1 ≤ c) (by omega : c < b) (by omega)
  have full := y.column_end u o v hc cb be ed ro ri c p ⟨hr,m₁⟩
  have face := (full_keep y.top y.sectors.split fit (by omega) (by omega) (by omega)
    y.p₁ y.p₂ lo hi).1 full
  have away {w : Fin n} (ne : p ≠ w) (t : r ∈ a.U.privatePath c b w) : False :=
    Set.disjoint_left.mp (a.U.full_apart (by omega) ne) full (private_full (by omega) (by omega) t)
  have one (t : r ∈ y.out.sheet.face) : False :=
    away (fun e => lo.ne (by rw [e]))
      (y.p₁ (y.sectors.roll.roll.roll.meet.subset ⟨t,face⟩))
  have two (t : r ∈ y.into.sheet.face) : False :=
    away (fun e => hi.ne (by rw [e])) (y.p₂ (y.sectors.meet.subset ⟨face,t⟩))
  have core := sector_core _ y.sectors.split
  rcases y.cell_cases ro ri hr with (t | t) | (t | t) | ⟨t,off⟩
  · exact one t
  · exact one (y.out_left.symm.subset (left_seams.subset
      ⟨t,face_rim core F.left_sub ⟨face,t⟩⟩)).1
  · exact two t
  · exact two (y.into_right.symm.subset ((Set.union_comm _ _).subset (right_seams.subset
      ⟨t,face_rim core F.right_sub ⟨face,t⟩⟩))).1
  have rim := Halo.common h ⟨core face,t⟩
  exact off (F.middle_sub (y.top_middle.symm.subset
    ((sector_outer y.top y.sectors.split).subset ⟨face,rim⟩)).2)

/-- A column which leaves the strip through the lower short sector. -/
theorem low_free {p q : Fin n} (lo : offset q (x.row.y (s.slot (z-1))) < offset q p)
    (hi : offset q p < offset q (x.row.y (s.slot (m+1)))) :
    Disjoint y.cell (a.U.privatePath c e p) := by
  rw [Set.disjoint_left]
  intro r hr m₁
  have fit := v.band_zone u.nest o a.robust (by omega : 1 ≤ c) (by omega : c < b) (by omega)
  have full := y.column_end u o v hc cb be ed ro ri c p ⟨hr,m₁⟩
  have face := (full_keep y.low y.sectors.roll.roll.split fit (by omega) (by omega) (by omega)
    y.p₃ y.p₄ lo hi).1 full
  have away {w : Fin n} (ne : p ≠ w) (t : r ∈ a.U.privatePath c b w) : False :=
    Set.disjoint_left.mp (a.U.full_apart (by omega) ne) full (private_full (by omega) (by omega) t)
  have one (t : r ∈ y.out.sheet.face) : False :=
    away (fun e => hi.ne (by rw [e])) (y.p₄ (y.sectors.roll.roll.meet.subset ⟨face,t⟩))
  have two (t : r ∈ y.into.sheet.face) : False :=
    away (fun e => lo.ne (by rw [e])) (y.p₃ (y.sectors.roll.meet.subset ⟨t,face⟩))
  have core := sector_core _ y.sectors.roll.roll.split
  rcases y.cell_cases ro ri hr with (t | t) | (t | t) | ⟨t,off⟩
  · exact one t
  · exact one (y.out_left.symm.subset (left_seams.subset
      ⟨t,face_rim core F.left_sub ⟨face,t⟩⟩)).1
  · exact two t
  · exact two (y.into_right.symm.subset ((Set.union_comm _ _).subset (right_seams.subset
      ⟨t,face_rim core F.right_sub ⟨face,t⟩⟩))).1
  have rim := Halo.common h ⟨core face,t⟩
  exact off (F.middle_sub (y.low_middle.symm.subset
    ((sector_outer y.low y.sectors.roll.roll.split).subset ⟨face,rim⟩)).2)

/-- A middle bar and the columns at both its ends. -/
theorem bar_free {t : ℕ} (mt : m+1 < t) (tz : t < z-1) (tw : t < x.w) :
    Disjoint y.cell (x.bar t) ∧
      Disjoint y.cell (a.U.privatePath c e (x.row.x ⟨t,tw⟩)) ∧
      Disjoint y.cell (a.U.privatePath c e (x.row.y ⟨t,tw⟩)) := by
  have zr := s.zr
  have down := x.down
  have val (i : ℕ) (hi : i ≤ x.l+k+1) : (s.slot i).val = i := s.value hi
  have one : s.slot (m+1) < ⟨t,tw⟩ := by
    rw [Fin.lt_def,val _ (by omega)]; exact mt
  have two : (⟨t,tw⟩ : Fin x.w) < s.slot (z-1) := by
    rw [Fin.lt_def,val _ (by omega)]; exact tz
  have up := y.top_free u o v hc cb be ed ro ri (p := x.row.x ⟨t,tw⟩) (q := x.o)
    (offset_mono _ (x.row.first one)) (offset_mono _ (x.row.first two))
  have lo := y.low_free u o v hc cb be ed ro ri (p := x.row.y ⟨t,tw⟩) (q := x.o)
    (offset_mono _ (down two)) (offset_mono _ (down one))
  refine ⟨?_,up,lo⟩
  rw [Set.disjoint_left]
  intro r hr mr
  have th := F.middle.thread t (by omega) (by omega)
  have inB : r ∈ F.B := th.sub mr
  have gate (i : Fin n) : a.U.stop (c-1) i ∈ a.U.privatePath c e i :=
    private_first a.U (by omega) (by omega) ed i
  -- On the border of the middle piece a bar has only its two pins.
  have edge (q : r ∈ nodes F.middleBox.rim) : False := by
    rcases th.ends r mr q with rfl | rfl
    · rw [x.upper.eq ⟨t,tw⟩] at hr
      exact Set.disjoint_left.mp up hr (gate _)
    rw [x.lower.eq ⟨t,tw⟩] at hr
    exact Set.disjoint_left.mp lo hr (gate _)
  have rim (q : r ∈ nodes (a.U.wheel c).rim) : False := by
    apply edge
    have := middle_seams.subset ⟨inB,q⟩
    change r ∈ nodes (Depth.Strip.four (x.pin true m) F.U₁ (x.pin true z) F.Q (x.pin false z)
      F.O₁ (x.pin false m) F.P.reverse)
    simp [Depth.Strip.four,Depth.segment] at this ⊢
    tauto
  rcases y.cell_cases ro ri hr with (q | q) | (q | q) | ⟨-,q⟩
  · exact rim (face_rim (sector_core _ y.sectors.roll.roll.roll.split) F.middle_sub ⟨q,inB⟩)
  · apply edge
    have := F.one.subset ⟨q,inB⟩
    change r ∈ nodes (Depth.Strip.four (x.pin true m) F.U₁ (x.pin true z) F.Q (x.pin false z)
      F.O₁ (x.pin false m) F.P.reverse)
    simp [Depth.Strip.four,Depth.segment] at this ⊢
    tauto
  · exact rim (face_rim (sector_core _ y.sectors.roll.split) F.middle_sub ⟨q,inB⟩)
  · apply edge
    have := F.two.subset ⟨inB,q⟩
    change r ∈ nodes (Depth.Strip.four (x.pin true m) F.U₁ (x.pin true z) F.Q (x.pin false z)
      F.O₁ (x.pin false m) F.P.reverse)
    simp [Depth.Strip.four,Depth.segment] at this ⊢
    tauto
  exact q (F.middle_sub inB)

end Crest

#print axioms Crest.top_free
#print axioms Crest.low_free
#print axioms Crest.bar_free
end GNRS.Tiles
