import Proofs.Combinatorics.GNRSOpeningCell
import Proofs.Combinatorics.GNRSCylinderIntersection

/-!
# Where the new surface meets the common society

The surface now contains the disk beyond row b and the long strip. It
meets each ring only in the far circuit of that ring, and it meets the
rest of the common society only on the rings. Together the surface and
the society cover the whole cell.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Column Depth Depth.Surface Round Flat Flat.Channel Flat.Channel.Fan
open Steiner Bend Strip Function

universe u
variable {V : Type u} [Fintype V] {E : SimpleGraph V} {M : List V} {T Z W K : Set V}
  {n d c b k room m z δ : ℕ} {a : Active E T Z M n d} {D : Column.Rotation a.P}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel b).rim}

/-- The two gaps of the rim are off the strip. -/
theorem Extract.gaps_off (x : Extract a h W K true k room) :
    Disjoint (nodes x.A ∪ nodes x.A') x.rung.T := by
  have o : Same (a.U.wheel c).rim (Depth.Strip.four x.rung.box.a x.rung.box.U x.rung.box.b x.A
    x.rung.box.c x.rung.box.O x.rung.box.r x.A') := x.order
  have nd := o.simple (a.U.wheel c).neat
  rw [Set.disjoint_left]
  intro v p q
  have rim : v ∈ nodes (a.U.wheel c).rim := by
    rw [o.vertices]
    simp [Depth.Strip.four] at p ⊢
    tauto
  have s : v ∈ x.rung.box.seams := x.rung.meet.subset ⟨q,rim⟩
  simp only [Depth.Strip.four,List.nodup_cons,List.nodup_append,List.mem_append,
    List.mem_cons] at nd
  simp only [Corners.seams,Depth.segment,Set.mem_union,mem_nodes,List.mem_cons,List.mem_append,
    List.not_mem_nil,or_false] at p s
  grind

namespace Crest
variable {x : Extract a h W K true k room} {s : Fan.Selection x.w x.l m z (x.l+k+1) δ}
  {F : x.Cut m z} (y : Crest x g s F)

theorem top_out : y.top.sheet.face ∩ y.out.sheet.face ⊆ nodes y.bareOut := by
  rw [Set.inter_comm,y.sectors.roll.roll.roll.meet,← y.same_out.vertices]
  intro v; simp [Depth.Strip.two,Depth.segment,Row.rail]; tauto

theorem low_out : y.low.sheet.face ∩ y.out.sheet.face ⊆ nodes y.bareOut := by
  rw [y.sectors.roll.roll.meet,← y.same_out.vertices]
  intro v; simp [Depth.Strip.two,Depth.segment,Row.rail]; tauto

theorem top_in : y.top.sheet.face ∩ y.into.sheet.face ⊆ nodes y.bareIn := by
  rw [y.sectors.meet,← y.same_in.vertices]
  intro v; simp [Depth.Strip.two,Depth.segment,Row.rail]; tauto

theorem low_in : y.low.sheet.face ∩ y.into.sheet.face ⊆ nodes y.bareIn := by
  rw [Set.inter_comm,y.sectors.roll.meet,← y.same_in.vertices]
  intro v; simp [Depth.Strip.two,Depth.segment,Row.rail]; tauto

/-- A sector meets a piece of the strip only on row c. -/
theorem face_rim {S : Set V} (hS : S ⊆ h.core) {B : Set V} (hB : B ⊆ x.rung.T) :
    S ∩ B ⊆ nodes (a.U.wheel c).rim :=
  fun _ q => strip_rim x ⟨hS q.1,hB q.2⟩

theorem mid_out : y.midSet ∩ y.outSet ⊆ nodes y.bareOut := by
  have left {v} (p : v ∈ F.A) (r : v ∈ nodes (a.U.wheel c).rim) : v ∈ y.out.sheet.face :=
    (y.out_left.symm.subset (left_seams.subset ⟨p,r⟩)).1
  have t := sector_core _ y.sectors.split
  have w := sector_core _ y.sectors.roll.roll.split
  rintro v ⟨(p | p) | p,q | q⟩
  · exact y.top_out ⟨p,q⟩
  · exact y.top_out ⟨p,left q (face_rim t F.left_sub ⟨p,q⟩)⟩
  · have r := face_rim (sector_core _ y.sectors.roll.roll.roll.split) F.middle_sub ⟨q,p⟩
    by_cases l : v ∈ F.A
    · have := F.one.subset ⟨l,p⟩
      rw [← y.same_out.vertices]
      simp [Depth.Strip.two,Depth.segment,Row.rail] at this ⊢
      tauto
    have o := (sector_outer y.out y.sectors.roll.roll.roll.split).subset ⟨q,r⟩
    have off : v ∉ nodes x.A' := fun f =>
      Set.disjoint_left.mp x.gaps_off (.inr f) (F.middle_sub p)
    have n : v ∉ nodes (Depth.segment x.rung.box.a F.U₀ (x.pin true m)) ∪
      nodes (Depth.segment (x.pin false m) F.O₀ x.rung.box.r) :=
        fun f => l (left_seams.symm.subset f).1
    rw [← y.same_out.vertices]
    simp [Depth.Strip.two,Depth.segment,Row.rail] at o off n ⊢
    tauto
  · have := F.one.subset ⟨q,p⟩
    rw [← y.same_out.vertices]
    simp [Depth.Strip.two,Depth.segment,Row.rail] at this ⊢
    tauto
  · exact y.low_out ⟨p,q⟩
  exact y.low_out ⟨p,left q (face_rim w F.left_sub ⟨p,q⟩)⟩

theorem mid_in : y.midSet ∩ y.inSet ⊆ nodes y.bareIn := by
  have right {v} (p : v ∈ F.C) (r : v ∈ nodes (a.U.wheel c).rim) : v ∈ y.into.sheet.face :=
    (y.into_right.symm.subset ((Set.union_comm _ _).subset (right_seams.subset ⟨p,r⟩))).1
  have t := sector_core _ y.sectors.split
  have w := sector_core _ y.sectors.roll.roll.split
  rintro v ⟨(p | p) | p,q | q⟩
  · exact y.top_in ⟨p,q⟩
  · exact y.top_in ⟨p,right q (face_rim t F.right_sub ⟨p,q⟩)⟩
  · have r := face_rim (sector_core _ y.sectors.roll.split) F.middle_sub ⟨q,p⟩
    by_cases l : v ∈ F.C
    · have := F.two.subset ⟨p,l⟩
      rw [← y.same_in.vertices]
      simp [Depth.Strip.two,Depth.segment,Row.rail] at this ⊢
      tauto
    have o := (sector_outer y.into y.sectors.roll.split).subset ⟨q,r⟩
    have off : v ∉ nodes x.A := fun f =>
      Set.disjoint_left.mp x.gaps_off (.inl f) (F.middle_sub p)
    have n : v ∉ nodes (Depth.segment (x.pin true z) F.U₂ x.rung.box.b) ∪
      nodes (Depth.segment x.rung.box.c F.O₂ (x.pin false z)) :=
        fun f => l (right_seams.symm.subset f).1
    rw [← y.same_in.vertices]
    simp [Depth.Strip.two,Depth.segment,Row.rail] at o off n ⊢
    tauto
  · have := F.two.subset ⟨p,q⟩
    rw [← y.same_in.vertices]
    simp [Depth.Strip.two,Depth.segment,Row.rail] at this ⊢
    tauto
  · exact y.low_in ⟨p,q⟩
  exact y.low_in ⟨p,right q (face_rim w F.right_sub ⟨p,q⟩)⟩

section Rows
variable (u : a.Cuts D) (o : Oriented a.U c h) (v : Oriented a.U b g)
  (hc : 1 ≤ c) (cb : c < b) (bd : b ≤ d)
include u o v hc cb bd

/-- Beyond row b there is neither strip nor society of row c. -/
theorem beyond {p : V} (m : p ∈ g.core) : p ∉ x.rung.T ∧ p ∉ h.society := by
  have r := v.strict u.nest o hc cb bd m
  exact ⟨fun q => r.2 (strip_rim x ⟨r.1,q⟩),fun q => r.2 (Halo.common h ⟨r.1,q⟩)⟩

theorem core_out : g.core ∩ y.outSet ⊆ nodes y.bareOut ∩ nodes (a.U.wheel b).rim := by
  rintro p ⟨m,q | q⟩
  · have e := (y.out.bottom_meet y.sectors.roll.roll.roll.split).subset
      ⟨q,by rwa [g.sheet_core]⟩
    refine ⟨?_,?_⟩
    · rw [← y.same_out.vertices]
      simp [Depth.Strip.two,Depth.segment] at e ⊢
      tauto
    rw [mem_nodes,y.sectors.inner.mem_iff]
    simp [Depth.Strip.four,Depth.segment] at e ⊢
    tauto
  exact ((beyond (x := x) u o v hc cb bd m).1 (F.left_sub q)).elim

theorem core_in : g.core ∩ y.inSet ⊆ nodes y.bareIn ∩ nodes (a.U.wheel b).rim := by
  rintro p ⟨m,q | q⟩
  · have e := (y.into.bottom_meet y.sectors.roll.split).subset ⟨q,by rwa [g.sheet_core]⟩
    refine ⟨?_,?_⟩
    · rw [← y.same_in.vertices]
      simp [Depth.Strip.two,Depth.segment] at e ⊢
      tauto
    rw [mem_nodes,y.sectors.inner.mem_iff]
    simp [Depth.Strip.four,Depth.segment] at e ⊢
    tauto
  exact ((beyond (x := x) u o v hc cb bd m).1 (F.right_sub q)).elim

end Rows

section Rings
variable (ro : Ring y.outGraph y.outSet (nearOut x) y.bareOut)
  (ri : Ring y.inGraph y.inSet (nearIn x) y.bareIn)
include ro ri

theorem cell_sub : y.cell ⊆ K := by
  have co : y.outSet ⊆ K := Set.union_subset
    ((sector_core _ y.sectors.roll.roll.roll.split).trans x.core)
    (F.left_sub.trans (x.rung.sub.trans Set.inter_subset_left))
  have ci : y.inSet ⊆ K := Set.union_subset
    ((sector_core _ y.sectors.roll.split).trans x.core)
    (F.right_sub.trans (x.rung.sub.trans Set.inter_subset_left))
  exact Set.union_subset (Set.union_subset (Set.union_subset (Set.union_subset
    (fun _ p => p.1.1) (ro.inside.trans co)) (ri.inside.trans ci)) co) ci

/-- Off the rings the common society is off the strip and off row c. -/
theorem cell_cases {p : V} (m : p ∈ y.cell) :
    p ∈ y.outSet ∨ p ∈ y.inSet ∨ p ∈ h.society ∧ p ∉ x.rung.T := by
  rcases m with (((m | m) | m) | m) | m
  · exact .inr (.inr ⟨m.1.2,m.2⟩)
  · exact .inl (ro.inside m)
  · exact .inr (.inl (ri.inside m))
  · exact .inl m
  exact .inr (.inl m)

theorem mid_cell : y.midSet ∩ y.cell ⊆ nodes y.bareOut ∪ nodes y.bareIn := by
  rintro p ⟨m,q⟩
  rcases y.cell_cases ro ri q with q | q | ⟨q,off⟩
  · exact .inl (y.mid_out ⟨m,q⟩)
  · exact .inr (y.mid_in ⟨m,q⟩)
  exfalso
  -- A vertex of a short sector on row c is on the strip.
  rcases m with (m | m) | m
  · have r := Halo.common h ⟨sector_core _ y.sectors.split m,q⟩
    have e := (sector_outer y.top y.sectors.split).subset ⟨m,r⟩
    exact off (F.middle_sub (y.top_middle.symm.subset e).2)
  · exact off (F.middle_sub m)
  have r := Halo.common h ⟨sector_core _ y.sectors.roll.roll.split m,q⟩
  have e := (sector_outer y.low y.sectors.roll.roll.split).subset ⟨m,r⟩
  exact off (F.middle_sub (y.low_middle.symm.subset e).2)

theorem core_cell (u : a.Cuts D) (o : Oriented a.U c h) (v : Oriented a.U b g)
    (hc : 1 ≤ c) (cb : c < b) (bd : b ≤ d) : g.core ∩ y.cell ⊆
      (nodes y.bareOut ∪ nodes y.bareIn) ∩ nodes (a.U.wheel b).rim := by
  rintro p ⟨m,q⟩
  rcases y.cell_cases ro ri q with q | q | q
  · exact (y.core_out u o v hc cb bd ⟨m,q⟩).imp_left .inl
  · exact (y.core_in u o v hc cb bd ⟨m,q⟩).imp_left .inr
  exact ((beyond (x := x) u o v hc cb bd m).2 q.1).elim

omit ro ri in
/-- Nothing of the cell is lost. -/
theorem covers (cb : c < b) (bd : b ≤ d) : K ⊆ g.core ∪ y.midSet ∪ y.cell := by
  intro p m
  by_cases t : p ∈ x.rung.T
  · rw [← F.cover] at t
    rcases t with (t | t) | t
    · exact .inr (.inl (.inr (.inr t)))
    · exact .inl (.inr (.inl (.inr t)))
    exact .inr (.inr (.inr t))
  by_cases q : p ∈ h.society
  · exact .inr (.inl (.inl (.inl (.inl ⟨⟨m,q⟩,t⟩))))
  have core : p ∈ h.core := by
    by_contra f
    exact q (h.society_iff.mpr (.inl f))
  by_cases e : p ∈ g.core
  · exact .inl (.inl e)
  have sep : Disjoint (nodes (a.U.wheel c).rim) (nodes (a.U.wheel b).rim) :=
    a.U.apart _ (by omega) _ bd (by omega)
  have zo : p ∈ (h.sheet a.robust).zone (g.sheet a.robust) := by
    rw [h.zone_eq a.robust g]
    exact ⟨core,g.society_iff.mpr (.inl e)⟩
  rw [← y.sectors.four_cover.union y.sectors.split sep] at zo
  rcases zo with (r | r) | (r | r)
  · exact .inl (.inr (.inl (.inl r)))
  · exact .inr (.inr (.inl r))
  · exact .inl (.inr (.inr r))
  exact .inr (.inl (.inr (.inl r)))

end Rings
end Crest

#print axioms Crest.mid_out
#print axioms Crest.mid_in
#print axioms Crest.mid_cell
#print axioms Crest.core_cell
#print axioms Crest.covers
end GNRS.Tiles
