import Proofs.Combinatorics.GNRSCappingFrame
import Proofs.Combinatorics.GNRSCylinderInclusion
import Proofs.Combinatorics.GNRSTilesMeeting
import Proofs.Combinatorics.GNRSTilesCoverage

/-!
# Intersections around a crosscap strip

A piece of the strip and a sector of the annulus meet only on the rim of
row c. Each of the eight incident pairs shares exactly one side, and all
these sides are arcs of the list of the rim.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Column Depth Depth.Surface Round Flat Flat.Channel Steiner Bend Strip

universe u
variable {V : Type u} [Fintype V] {E : SimpleGraph V} {M : List V} {T Z W K : Set V}
  {n d c b k room m z δ : ℕ} {a : Active E T Z M n d} {D : Column.Rotation a.P}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel b).rim}

/-- The society meets the closed disk only on the rim. -/
theorem Halo.common {G P : SimpleGraph V} {R : Set V} {D₀ : Column.Rotation P} {L : List V}
    (h : Halo G Z K R D₀ L) : h.core ∩ h.society ⊆ nodes L := by
  rintro v ⟨p,q⟩
  exact (h.society_iff.mp q).resolve_left (fun r => r p)

omit [Fintype V] in
theorem piece_meet {R Q A B F : Set V} (face : F ∩ Q ⊆ R) (rim : Q ∩ R = A ∪ B)
    (left : A ⊆ F) (right : Disjoint B (F ∩ R)) : F ∩ Q = A := by
  apply Set.Subset.antisymm
  · rintro v ⟨f,q⟩
    have r := face ⟨f,q⟩
    exact (rim.subset ⟨q,r⟩).resolve_right fun b => Set.disjoint_left.mp right b ⟨f,r⟩
  exact fun v m => ⟨left m,(rim.symm.subset (.inl m)).1⟩

namespace Crown
variable {x : Extract a h W K false k room} {s : Fan.Selection x.w x.l m z (x.l+k+1) δ}
  {F : x.Cut m z} (y : Crown x g s F)

/-- The gap between the ends of the upper and the lower side. -/
abbrev one : Span (y.B₀ ++ x.pin true z :: (F.U₂ ++ x.rung.box.b :: (x.A ++ x.rung.box.r ::
    (F.O₀.reverse ++ x.pin false m :: y.B₁)))) (x.pin true z) x.rung.box.b x.rung.box.r
    (x.pin false m) := ⟨y.B₀,F.U₂,x.A,F.O₀.reverse,y.B₁,rfl⟩

/-- The other gap. -/
abbrev two : Span (y.D₀ ++ x.pin false z :: (F.O₂.reverse ++ x.rung.box.c :: (x.A' ++
    x.rung.box.a :: (F.U₀ ++ x.pin true m :: y.D₁)))) (x.pin false z) x.rung.box.c x.rung.box.a
    (x.pin true m) := ⟨y.D₀,F.O₂.reverse,x.A',F.U₀,y.D₁,rfl⟩

/-- The four sectors in cyclic order: above the strip, the first gap,
below the strip, the second gap. -/
abbrev top := y.sectors.cut
abbrev gap := y.sectors.roll.cut
abbrev low := y.sectors.roll.roll.cut
abbrev gap' := y.sectors.roll.roll.roll.cut

theorem face_strip {F' : Set V} (sub : F' ⊆ h.core) :
    F' ∩ x.rung.T ⊆ nodes (a.U.wheel c).rim :=
  fun _ q => Halo.common h ⟨sub q.1,(x.rung.sub q.2).2⟩

theorem face_core {p q r t : V} {I J I' J' P Q : List V}
    (r : (h.sheet a.robust).Cuts (g.sheet a.robust) p q r t I J I' J' P Q)
    (e : (h.sheet a.robust).Split (g.sheet a.robust) r.sheet r.flip.sheet) :
    r.sheet.face ⊆ h.core := by
  rw [← h.sheet_core a.robust]
  exact Sheet.arrows_sub _ _ e.sub

theorem apart_gaps : Disjoint (nodes (Depth.segment (a.U.start c (x.row.x (s.slot (z-1))))
      (y.B₀ ++ x.pin true z :: (F.U₂ ++ x.rung.box.b :: (x.A ++ x.rung.box.r ::
        (F.O₀.reverse ++ x.pin false m :: y.B₁)))) (a.U.start c (x.row.y (s.slot (m+1))))))
    (nodes (Depth.segment (a.U.start c (x.row.y (s.slot (z-1))))
      (y.D₀ ++ x.pin false z :: (F.O₂.reverse ++ x.rung.box.c :: (x.A' ++ x.rung.box.a ::
        (F.U₀ ++ x.pin true m :: y.D₁)))) (a.U.start c (x.row.x (s.slot (m+1)))))) :=
  Sheet.opposite_inter
    (y.sectors.roll.outer.nodup_iff.mp (h.sheet a.robust).circuit.nd)

theorem apart_sides : Disjoint
    (nodes (Depth.segment (a.U.start c (x.row.x (s.slot (m+1)))) y.A
      (a.U.start c (x.row.x (s.slot (z-1))))))
    (nodes (Depth.segment (a.U.start c (x.row.y (s.slot (m+1)))) y.C
      (a.U.start c (x.row.y (s.slot (z-1)))))) :=
  Sheet.opposite_inter (y.sectors.outer.nodup_iff.mp (h.sheet a.robust).circuit.nd)

theorem left_seams : F.A ∩ nodes (a.U.wheel c).rim =
    nodes (Depth.segment x.rung.box.a F.U₀ (x.pin true m)) ∪
      nodes (Depth.segment (x.pin false m) F.O₀ x.rung.box.r) := (F.meet x.rung.meet).1
theorem right_seams : F.C ∩ nodes (a.U.wheel c).rim =
    nodes (Depth.segment (x.pin true z) F.U₂ x.rung.box.b) ∪
      nodes (Depth.segment x.rung.box.c F.O₂ (x.pin false z)) := (F.meet x.rung.meet).2.2
theorem middle_seams : F.B ∩ nodes (a.U.wheel c).rim =
    nodes (Depth.segment (x.pin true m) F.U₁ (x.pin true z)) ∪
      nodes (Depth.segment (x.pin false z) F.O₁ (x.pin false m)) := (F.meet x.rung.meet).2.1

omit [Fintype V] in
theorem back_segment (p q : V) (L : List V) :
    nodes (Depth.segment p L q) = nodes (Depth.segment q L.reverse p) := by
  ext v; simp [Depth.segment]; tauto

/-- The first gap meets the left piece in its lower side. -/
theorem gap_left : y.gap.sheet.face ∩ F.A =
    nodes (Depth.segment x.rung.box.r F.O₀.reverse (x.pin false m)) := by
  rw [← back_segment]
  have o := sector_outer y.gap y.sectors.roll.split
  refine piece_meet ((Set.inter_subset_inter_right _ F.left_sub).trans
    (face_strip (face_core _ y.sectors.roll.split))) (left_seams.trans (Set.union_comm _ _)) ?_ ?_
  · refine Set.Subset.trans ?_ (o.symm.subset.trans Set.inter_subset_left)
    intro v; simp [Depth.segment]; tauto
  rw [o]
  refine y.apart_gaps.symm.mono_left ?_
  intro v; simp [Depth.segment]; tauto

/-- The first gap meets the right piece in its upper side. -/
theorem gap_right : y.gap.sheet.face ∩ F.C =
    nodes (Depth.segment (x.pin true z) F.U₂ x.rung.box.b) := by
  have o := sector_outer y.gap y.sectors.roll.split
  refine piece_meet ((Set.inter_subset_inter_right _ F.right_sub).trans
    (face_strip (face_core _ y.sectors.roll.split))) right_seams ?_ ?_
  · refine Set.Subset.trans ?_ (o.symm.subset.trans Set.inter_subset_left)
    intro v; simp [Depth.segment]; tauto
  rw [o]
  refine y.apart_gaps.symm.mono_left ?_
  intro v; simp [Depth.segment]; tauto

theorem gap'_left : y.gap'.sheet.face ∩ F.A =
    nodes (Depth.segment x.rung.box.a F.U₀ (x.pin true m)) := by
  have o := sector_outer y.gap' y.sectors.roll.roll.roll.split
  refine piece_meet ((Set.inter_subset_inter_right _ F.left_sub).trans
    (face_strip (face_core _ y.sectors.roll.roll.roll.split))) left_seams ?_ ?_
  · refine Set.Subset.trans ?_ (o.symm.subset.trans Set.inter_subset_left)
    intro v; simp [Depth.segment]; tauto
  rw [o]
  refine y.apart_gaps.mono_left ?_
  intro v; simp [Depth.segment]; tauto

theorem gap'_right : y.gap'.sheet.face ∩ F.C =
    nodes (Depth.segment x.rung.box.c F.O₂ (x.pin false z)) := by
  have o := sector_outer y.gap' y.sectors.roll.roll.roll.split
  refine piece_meet ((Set.inter_subset_inter_right _ F.right_sub).trans
    (face_strip (face_core _ y.sectors.roll.roll.roll.split)))
    (right_seams.trans (Set.union_comm _ _)) ?_ ?_
  · refine Set.Subset.trans ?_ (o.symm.subset.trans Set.inter_subset_left)
    intro v; simp [Depth.segment]; tauto
  rw [o]
  refine y.apart_gaps.mono_left ?_
  intro v; simp [Depth.segment]; tauto

/-- The other two sectors meet the middle of the strip in their whole
outer sides. -/
theorem top_middle : y.top.sheet.face ∩ F.B =
    nodes (Depth.segment (a.U.start c (x.row.x (s.slot (m+1)))) y.A
      (a.U.start c (x.row.x (s.slot (z-1))))) := by
  apply sector_meet y.top y.sectors.split
  · rw [h.sheet_core]
    exact (Set.inter_subset_inter_right _ F.middle_sub).trans (face_strip Set.Subset.rfl)
  refine Set.Subset.trans ?_ ((Set.Subset.trans Set.subset_union_left
    middle_seams.symm.subset).trans Set.inter_subset_left)
  rw [y.upper]
  intro v; simp [Depth.segment]; tauto

theorem low_middle : y.low.sheet.face ∩ F.B =
    nodes (Depth.segment (a.U.start c (x.row.y (s.slot (m+1)))) y.C
      (a.U.start c (x.row.y (s.slot (z-1))))) := by
  apply sector_meet y.low y.sectors.roll.roll.split
  · rw [h.sheet_core]
    exact (Set.inter_subset_inter_right _ F.middle_sub).trans (face_strip Set.Subset.rfl)
  refine Set.Subset.trans ?_ ((Set.Subset.trans Set.subset_union_right
    middle_seams.symm.subset).trans Set.inter_subset_left)
  rw [back_segment (x.pin false z),y.lower]
  intro v; simp [Depth.segment]; tauto

end Crown

#print axioms Crown.gap_left
#print axioms Crown.gap_right
#print axioms Crown.gap'_left
#print axioms Crown.gap'_right
#print axioms Crown.top_middle
#print axioms Crown.low_middle
end GNRS.Tiles
