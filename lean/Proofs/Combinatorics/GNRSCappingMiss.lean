import Proofs.Combinatorics.GNRSCappingMerge
import Proofs.Combinatorics.GNRSOpeningFar
import Proofs.Combinatorics.GNRSOpeningTrace
import Proofs.Combinatorics.GNRSGluingInside

/-!
# The inner bars miss the new cell

The new cell consists of the vertices left inside row c and of the new
ring. A bar strictly inside the middle piece misses both. The columns
through its two ends run in the sectors that prolong the strip, and
then beyond row b, so they also miss the new cell.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Column Depth Depth.Surface Round Flat Flat.Channel
open Flat.Channel.Fan Steiner Bend Strip

universe u
variable {V : Type u} [Fintype V] {E : SimpleGraph V} {M : List V} {T Z W K : Set V}
  {n d c b e k room m z δ : ℕ} {a : Active E T Z M n d} {D : Column.Rotation a.P}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel b).rim}

/-- On its first row a column has only its own block. -/
theorem private_block {P : SimpleGraph V} (U : Channel P n d) (ce : c < e) (ed : e ≤ d) {p : Fin n}
    {w : V} (q : w ∈ U.privatePath c e p) (r : w ∈ (U.wheel c).rim) : w ∈ (U.wheel c).block p := by
  rcases q with rfl | ⟨s,cs,se,q | q⟩
  · exact (Set.disjoint_left.mp (U.apart c (by omega) e ed ce.ne) r
      (U.stop_rim (by omega) ed p)).elim
  · rcases cs.eq_or_lt with rfl | lt
    · exact q
    exact (Set.disjoint_left.mp (U.apart c (by omega) s (by omega) lt.ne) r
      ((U.wheel s).sub p q)).elim
  exact (Set.disjoint_left.mp (U.clear s (by omega) p c (by omega)) q r).elim

/-- Cut a column at row b. -/
theorem Active.column_cut (u : a.Cuts D) (v : Oriented a.U b g) (cb : c < b) (be : b < e)
    (ed : e ≤ d) {p : Fin n} {w : V} (q : w ∈ a.U.privatePath c e p) :
    w ∈ a.U.fullColumn c b p ∨ w ∈ g.core ∧ w ∉ (a.U.wheel b).rim := by
  rcases q with rfl | ⟨s,cs,se,q | q⟩
  · have r := a.U.stop_rim (by omega) ed p
    exact .inr ⟨v.behind u.nest (by omega) be.le ed r,
      Set.disjoint_right.mp (a.U.apart b (by omega) e ed be.ne) r⟩
  · rcases lt_trichotomy s b with lt | rfl | lt
    · exact .inl (.inl ⟨s,cs,lt,.inl q⟩)
    · exact .inl (.inr q)
    have r := (a.U.wheel s).sub p q
    exact .inr ⟨v.behind u.nest (by omega) lt.le (by omega) r,
      Set.disjoint_right.mp (a.U.apart b (by omega) s (by omega) lt.ne) r⟩
  by_cases lt : s < b
  · exact .inl (.inl ⟨s,cs,lt,.inr q⟩)
  exact .inr ⟨v.mid_core u.nest (by omega) (by omega) (by omega) p q,
    Set.disjoint_left.mp (a.U.clear s (by omega) p b (by omega)) q⟩

omit [Fintype V] in
/-- The two gaps of a rim do not meet its two seams. -/
theorem seams_gaps {q : Corners V} {A A' : List V} {w : V}
    (nd : (Depth.Strip.four q.a q.U q.b A q.r q.O.reverse q.c A').Nodup)
    (p : w ∈ q.seams) (r : w ∈ nodes A ∪ nodes A') : False := by
  simp only [Corners.seams,Depth.segment,Set.mem_union,mem_nodes,List.mem_cons,List.mem_append,
    List.not_mem_nil,or_false] at p r
  simp only [Depth.Strip.four,List.nodup_cons,List.nodup_append',List.mem_append,List.mem_cons,
    List.mem_reverse,List.disjoint_left,not_or] at nd
  grind

namespace Crown
variable {x : Extract a h W K false k room} {s : Fan.Selection x.w x.l m z (x.l+k+1) δ}
  {F : x.Cut m z} (y : Crown x g s F)

/-- The new near rim does not touch the middle piece. -/
theorem near_middle (hc : 1 ≤ c) (cd : c < d) (hk : 2 ≤ k) : Disjoint (nodes x.near) F.B := by
  rw [Set.disjoint_left]
  intro w q p
  rw [x.near_nodes] at q
  rcases q with (q | q) | q
  · exact Set.disjoint_left.mp F.flanks.2 q (.inr p)
  · exact Set.disjoint_left.mp F.flanks.1 q (.inl p)
  have r := (x.near_order hc cd hk).symm.subset (.inr q)
  have t := x.rung.meet.subset ⟨F.middle_sub p,r⟩
  have nd := (x.straight hc cd hk).nodup_iff.mp (a.U.wheel c).neat
  exact seams_gaps nd t q

/-- The two sectors contain the columns between the outer bars. -/
theorem arm_sector (u : a.Cuts D) (o : Oriented a.U c h) (v : Oriented a.U b g) (hc : 1 ≤ c)
    (cb : c < b) (bd : b ≤ d) {p : Fin n}
    (hp : (offset x.o (x.row.x (s.slot (m+1))) < offset x.o p ∧
        offset x.o p < offset x.o (x.row.x (s.slot (z-1)))) ∨
      offset x.o (x.row.y (s.slot (m+1))) < offset x.o p ∧
        offset x.o p < offset x.o (x.row.y (s.slot (z-1)))) :
    (a.U.fullColumn c b p ⊆ h.core ∧ nodes ((a.U.wheel c).block p) ⊆ F.B) ∧
      Disjoint (a.U.fullColumn c b p) y.ringSet := by
  have fit := v.band_zone u.nest o a.robust hc cb bd
  have away {i : Fin n} (ne : offset x.o i ≠ offset x.o p) {w : V}
      (q : w ∈ a.U.fullColumn c b p) (r : w ∈ a.U.privatePath c b i) : False :=
    Set.disjoint_left.mp (a.U.full_apart bd fun e => ne (congrArg _ e)) (private_full
      (by omega) bd r) q
  -- It is enough to exclude the two gaps.
  have finish (core : a.U.fullColumn c b p ⊆ h.core)
      (off : ∀ w ∈ a.U.fullColumn c b p,
        ¬ (w ∈ y.gap.sheet.face ∨ w ∈ y.gap'.sheet.face)) :
      Disjoint (a.U.fullColumn c b p) y.ringSet := by
    rw [Set.disjoint_left]
    rintro w q (((r | r) | r) | r)
    · exact off w q (.inl r)
    · exact off w q (y.outer_rim (.inl r) (face_strip (x := x) Set.Subset.rfl
        ⟨core q,F.left_sub r⟩))
    · exact off w q (.inr r)
    exact off w q (y.outer_rim (.inr r) (face_strip (x := x) Set.Subset.rfl
      ⟨core q,F.right_sub r⟩))
  rcases hp with ⟨lo,hi⟩ | ⟨lo,hi⟩
  · have keep := (full_keep y.top y.sectors.split fit hc cb bd y.p₁ y.p₂ lo hi).1
    have core := keep.trans (face_core _ y.sectors.split)
    refine ⟨⟨core,fun w q => ?_⟩,finish core ?_⟩
    · have r := (a.U.wheel c).between_inner x.o lo hi (a.U.first _ (by omega) _)
        (a.U.first _ (by omega) _) y.top.outer q
      exact (y.top_middle.symm.subset (List.mem_cons_of_mem _ (List.mem_append_left _ r))).2
    rintro w q (r | r)
    · exact away hi.ne' q (y.p₂ (y.sectors.meet.subset ⟨keep q,r⟩))
    exact away lo.ne q (y.p₁ (y.sectors.roll.roll.roll.meet.subset ⟨r,keep q⟩))
  have keep := (full_keep y.low y.sectors.roll.roll.split fit hc cb bd y.p₃ y.p₄ lo hi).1
  have core := keep.trans (face_core _ y.sectors.roll.roll.split)
  refine ⟨⟨core,fun w q => ?_⟩,finish core ?_⟩
  · have r := (a.U.wheel c).between_inner x.o lo hi (a.U.first _ (by omega) _)
      (a.U.first _ (by omega) _) y.low.outer q
    exact (y.low_middle.symm.subset (List.mem_cons_of_mem _ (List.mem_append_left _ r))).2
  rintro w q (r | r)
  · exact away lo.ne q (y.p₃ (y.sectors.roll.meet.subset ⟨r,keep q⟩))
  exact away hi.ne' q (y.p₄ (y.sectors.roll.roll.meet.subset ⟨keep q,r⟩))

/-- The ring reaches the region beyond row b only on that row. -/
theorem ring_last (u : a.Cuts D) (o : Oriented a.U c h) (v : Oriented a.U b g) (hc : 1 ≤ c)
    (cb : c < b) (bd : b ≤ d) {w : V} (p : w ∈ g.core) (q : w ∈ y.ringSet) :
    w ∈ (a.U.wheel b).rim := by
  have e := y.gap.bottom_meet y.sectors.roll.split
  have e' := y.gap'.bottom_meet y.sectors.roll.roll.roll.split
  rw [g.sheet_core] at e e'
  have r := v.strict u.nest o hc cb bd p
  have off (t : w ∈ x.rung.T) : False :=
    r.2 (face_strip (F' := h.core) (x := x) Set.Subset.rfl ⟨r.1,t⟩)
  rcases q with ((q | q) | q) | q
  · exact y.gap.lower (e.subset ⟨q,p⟩)
  · exact (off (F.left_sub q)).elim
  · exact y.gap'.lower (e'.subset ⟨q,p⟩)
  exact (off (F.right_sub q)).elim

/-- What remains inside row c. -/
abbrev left (_ : Crown x g s F) : Set V := survivors (K ∩ h.society) x.rung.T {x.near}

theorem left_near {w : V} (p : w ∈ y.left) (q : w ∈ x.rung.T) : w ∈ nodes x.near := by
  rcases p with p | p
  · exact (p.2 q).elim
  rwa [exposed_one] at p

theorem left_sub (hc : 1 ≤ c) (cd : c < d) (hk : 2 ≤ k) : y.left ⊆ K ∩ h.society := by
  rintro w (p | p)
  · exact p.1
  rw [exposed_one,x.near_nodes] at p
  rcases p with p | p
  · obtain ⟨_,f⟩ := x.rung.ladder.patch
    exact x.rung.sub (f.inside (fronts_rim _ _ _ p))
  have r := (x.near_order hc cd hk).symm.subset (.inr p)
  exact ⟨x.core (h.rim r),h.society_iff.mpr (.inr r)⟩

/-- The columns at the inner bars miss the new cell. -/
theorem arm_miss (u : a.Cuts D) (o : Oriented a.U c h) (v : Oriented a.U b g) (hc : 1 ≤ c)
    (cb : c < b) (be : b < e) (ed : e ≤ d) (hk : 2 ≤ k) {p : Fin n}
    (hp : (offset x.o (x.row.x (s.slot (m+1))) < offset x.o p ∧
        offset x.o p < offset x.o (x.row.x (s.slot (z-1)))) ∨
      offset x.o (x.row.y (s.slot (m+1))) < offset x.o p ∧
        offset x.o p < offset x.o (x.row.y (s.slot (z-1)))) :
    Disjoint (y.left ∪ y.ringSet) (a.U.privatePath c e p) := by
  obtain ⟨⟨core,mid⟩,ring⟩ := y.arm_sector u o v hc cb (by omega) hp
  rw [Set.disjoint_left]
  rintro w (q | q) r
  · have deep : w ∈ h.core := a.private_core o hc le_rfl (by omega) ed p r
    have rim := Halo.common h ⟨deep,(y.left_sub hc (by omega) hk q).2⟩
    have inB := mid (private_block a.U (by omega) ed r rim)
    exact Set.disjoint_left.mp (near_middle (x := x) (F := F) hc (by omega) hk)
      (y.left_near q (F.middle_sub inB)) inB
  rcases a.column_cut u v cb be ed r with r | ⟨r,off⟩
  · exact Set.disjoint_left.mp ring r q
  exact off (y.ring_last u o v hc cb (by omega) r q)

/-- The inner bars miss the new cell. -/
theorem bar_miss (u : a.Cuts D) (o : Oriented a.U c h) (v : Oriented a.U b g) (hc : 1 ≤ c)
    (cb : c < b) (bd : b ≤ d) (hk : 2 ≤ k) {j : ℕ} (lo : m+1 < j) (hi : j < z-1) :
    Disjoint (y.left ∪ y.ringSet) (x.bar j) := by
  have lm := s.lm
  have zr := s.zr
  have t := F.middle.thread j (by omega) (by omega)
  have value {i} (h : i ≤ x.l+k+1) : (s.slot i).val = i := s.value h
  have lt {i j} (hj : j ≤ x.l+k+1) (h : i < j) : s.slot i < s.slot j := by
    rw [Fin.lt_def,value (by omega),value hj]
    exact h
  have away {p : Fin n} {w : V} (hp : (offset x.o (x.row.x (s.slot (m+1))) < offset x.o p ∧
        offset x.o p < offset x.o (x.row.x (s.slot (z-1)))) ∨
      offset x.o (x.row.y (s.slot (m+1))) < offset x.o p ∧
        offset x.o p < offset x.o (x.row.y (s.slot (z-1))))
      (e : w = a.U.stop (c-1) p) (q : w ∈ y.ringSet) : False := by
    refine Set.disjoint_left.mp (y.arm_sector u o v hc cb bd hp).2 ?_ q
    rw [e]
    exact .inl ⟨c,le_rfl,cb,.inl (a.U.stop_block hc (by omega) p)⟩
  have up : StrictMono (clock x.o ∘ x.row.y) := x.sorted
  rw [Set.disjoint_left]
  rintro w (q | q) r
  · have inB := t.sub r
    exact Set.disjoint_left.mp (near_middle (x := x) (F := F) hc (by omega) hk)
      (y.left_near q (F.middle_sub inB)) inB
  -- On row c the bar has only its two ends.
  have finish (core : w ∈ h.core) : False := by
    have rim := face_strip (x := x) Set.Subset.rfl ⟨core,F.middle_sub (t.sub r)⟩
    have on : w ∈ nodes F.middleBox.rim := by
      have k := middle_seams.subset ⟨t.sub r,rim⟩
      change w ∈ nodes (Depth.Strip.four _ _ _ _ _ _ _ _)
      simp only [Depth.segment,Set.mem_union,mem_nodes,List.mem_cons,List.mem_append,
        List.not_mem_nil,or_false,Depth.Strip.four] at k ⊢
      grind
    rcases t.ends w r on with e | e
    · refine away (p := x.row.x (s.slot j)) (.inl ?_) (e.trans (s.pin_at x.upper (by omega))) q
      exact ⟨offset_mono _ (x.row.first (lt (by omega) lo)),
        offset_mono _ (x.row.first (lt (by omega) hi))⟩
    refine away (p := x.row.y (s.slot j)) (.inr ?_) (e.trans (s.pin_at x.lower (by omega))) q
    exact ⟨offset_mono _ (up (lt (by omega) lo)),offset_mono _ (up (lt (by omega) hi))⟩
  have clear := F.intact (t := j) (by omega) (by omega) (by omega) (by omega)
  rcases q with ((q | q) | q) | q
  · exact finish (face_core _ y.sectors.roll.split q)
  · exact Set.disjoint_left.mp clear (.inl (F.one.subset ⟨q,t.sub r⟩)) r
  · exact finish (face_core _ y.sectors.roll.roll.roll.split q)
  exact Set.disjoint_left.mp clear (.inr (F.two.subset ⟨t.sub r,q⟩)) r

end Crown

#print axioms Crown.near_middle
#print axioms Crown.arm_sector
#print axioms Crown.ring_last
#print axioms Crown.arm_miss
#print axioms Crown.bar_miss
end GNRS.Tiles
