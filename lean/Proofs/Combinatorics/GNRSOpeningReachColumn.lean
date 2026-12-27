import Proofs.Combinatorics.GNRSOpeningBridge
import Proofs.Combinatorics.GNRSOpeningReachOrder

/-!
# The columns over the two gaps

A column between the ends of bar z runs in the sector over the inner
gap, from row c to row b. On row c its block lies strictly between the
pins of bar z, so it does not meet the middle piece of the strip. The
two sectors which prolong the strip meet the sector of the gap only in
its radial sides. So the column avoids the whole new surface, except
for its last gate on row b. The outer gap is treated in the same way.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Column Depth Depth.Surface Round Flat Flat.Channel Flat.Channel.Fan
open Steiner Bend Strip Function

universe u
variable {V : Type u} [Fintype V] {E : SimpleGraph V} {M : List V} {T Z W K S : Set V}
  {n d c b k room m z δ : ℕ} {a : Active E T Z M n d} {D : Column.Rotation a.P}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel b).rim}

/-- A column stopped before row b avoids the region beyond row b. -/
theorem Active.column_core (v : Oriented a.U b g) (hb : 1 ≤ b) (bd : b ≤ d) (p : Fin n) :
    Disjoint (a.U.column c b p) g.core := by
  rw [Set.disjoint_left]
  intro w m q
  rcases a.arm_region v bd c p (.inr m) with r | ⟨j,rfl⟩
  · exact r q
  exact Set.disjoint_left.mp (a.U.column_rim bd p) m (a.U.stop_rim hb bd j)

omit [Fintype V] in
/-- On its first row, a column has only its own block. -/
theorem column_block {P : SimpleGraph V} (U : Channel P n d) (cb : c < b) (bd : b ≤ d) {p : Fin n}
    {w : V} (m : w ∈ U.column c b p) (r : w ∈ (U.wheel c).rim) : w ∈ (U.wheel c).block p := by
  have r := ((U.wheel c).rotation p).mem_iff.mp r
  obtain ⟨j,_,_,q⟩ := (U.wheel c).run_mem p le_rfl r
  by_cases e : j = p
  · exact e ▸ q
  exact (Set.disjoint_left.mp (U.columns (a := c) bd e) ⟨c,le_rfl,cb,.inl q⟩ m).elim

omit [Fintype V] in
/-- The rim is simple, so an entry of a gap is not on the two other sides. -/
theorem four_gaps {A B C R : List V} {e f i j w : V}
    (nd : (Depth.Strip.four e A f B i C j R).Nodup)
    (hw : w ∈ nodes (Depth.segment j R e) ∪ nodes (Depth.segment f B i)) : w ∉ A ∧ w ∉ C := by
  have one : (e :: (A ++ (f :: (B ++ i :: (C ++ j :: R))))).Nodup := nd
  have two : ((e :: (A ++ f :: (B ++ [i]))) ++ (C ++ j :: R)).Nodup := by
    simpa [Depth.Strip.four] using nd
  obtain ⟨e₁,t₁⟩ := nodup_cons.mp one
  have d₁ := (nodup_append'.mp t₁).2.2
  obtain ⟨-,t₂,d₂⟩ := nodup_append'.mp two
  have d₃ := (nodup_append'.mp t₂).2.2
  simp only [Depth.segment,Set.mem_union,mem_nodes,mem_cons,mem_append,not_mem_nil,or_false] at hw
  constructor
  · intro m
    have off := fun q => d₁ m q
    rcases hw with (rfl|q|rfl)|(rfl|q|rfl)
    · exact off (by simp)
    · exact off (by simp [q])
    · exact e₁ (by simp [m])
    · exact off (by simp)
    · exact off (by simp [q])
    exact off (by simp)
  intro m
  rcases hw with (rfl|q|rfl)|(rfl|q|rfl)
  · exact d₃ m (by simp)
  · exact d₃ m (by simp [q])
  · exact d₂ (by simp) (mem_append_left _ m)
  · exact d₂ (by simp) (mem_append_left _ m)
  · exact d₂ (by simp [q]) (mem_append_left _ m)
  exact d₂ (by simp) (mem_append_left _ m)

namespace Crest
variable {x : Extract a h W K true k room} {s : Fan.Selection x.w x.l m z (x.l+k+1) δ}
  {F : x.Cut m z} (y : Crest x g s F)

/-- The rim of row c with the four pins of the middle piece. -/
theorem pins_rim (hc : 1 ≤ c) (cd : c < d) (hk : 2 ≤ k) :
    (a.U.wheel c).rim ~r Depth.Strip.four (x.pin true z)
      (F.U₂ ++ x.rung.box.b :: (x.A ++ x.rung.box.c :: F.O₂)) (x.pin false z) F.O₁
      (x.pin false m) (F.O₀ ++ x.rung.box.r :: (x.A' ++ x.rung.box.a :: F.U₀))
      (x.pin true m) F.U₁ := by
  have rot := x.forward hc cd hk
  have hU : x.rung.box.U = _ := F.upper
  have hO : x.rung.box.O = _ := F.lower
  unfold Extract.ring at rot
  rw [hU,hO] at rot
  refine rot.trans ?_
  have := List.isRotated_append (l := x.rung.box.a :: (F.U₀ ++ x.pin true m :: F.U₁))
    (l' := x.pin true z :: (F.U₂ ++ x.rung.box.b :: (x.A ++ x.rung.box.c ::
      (F.O₂ ++ x.pin false z :: (F.O₁ ++ x.pin false m :: (F.O₀ ++ x.rung.box.r :: x.A'))))))
  simpa [Depth.Strip.four] using this

/-- A column whose block lies over one of the two gaps avoids the
middle piece of the strip. -/
theorem column_middle (hc : 1 ≤ c) (cb : c < b) (bd : b ≤ d) (hk : 2 ≤ k) {p : Fin n}
    (core : a.U.column c b p ⊆ h.core)
    (gap : nodes ((a.U.wheel c).block p) ⊆
        nodes (F.U₂ ++ x.rung.box.b :: (x.A ++ x.rung.box.c :: F.O₂)) ∨
      nodes ((a.U.wheel c).block p) ⊆
        nodes (F.O₀ ++ x.rung.box.r :: (x.A' ++ x.rung.box.a :: F.U₀))) :
    Disjoint (a.U.column c b p) F.B := by
  rw [Set.disjoint_left]
  intro w q f
  have r := strip_rim x ⟨core q,F.middle_sub f⟩
  have hw := middle_seams.subset ⟨f,r⟩
  have rot := pins_rim (F := F) hc (by omega) hk
  have nd := rot.nodup_iff.mp (a.U.wheel c).neat
  have mem := column_block a.U cb bd q r
  have off := four_gaps nd hw
  exact gap.elim (fun g => off.1 (g mem)) fun g => off.2 (g mem)

section Sectors
variable (u : a.Cuts D) (o : Oriented a.U c h) (v : Oriented a.U b g) (hc : 2 ≤ c)
  (cb : c < b) (bd : b < d) (hk : 2 ≤ k) (old : S ∩ K ⊆ g.core)
include u o v hc cb bd hk old

theorem column_into {q p : Fin n}
    (lo : offset q (x.row.x (s.slot (z-1))) < offset q p)
    (hi : offset q p < offset q (x.row.y (s.slot (z-1))))
    (lo' : offset q (x.row.x (s.slot z)) < offset q p)
    (hi' : offset q p < offset q (x.row.y (s.slot z))) :
    a.U.privatePath c b p ⊆ y.into.sheet.face ∧
      Disjoint (a.U.column c b p) (S ∪ g.core ∪ y.midSet) := by
  have zr := s.zr
  have fit := v.band_zone u.nest o a.robust (by omega : 1 ≤ c) cb bd.le
  have keep : a.U.privatePath c b p ⊆ y.into.sheet.face := fun w m =>
    (sector_keep (o := q) y.into y.sectors.roll.split fit (by omega) cb bd.le y.p₂ y.p₃ lo hi m).2.1
  have sub : a.U.column c b p ⊆ y.into.sheet.face := fun w m => keep (.inr m)
  have core := sub.trans (sector_core _ y.sectors.roll.split)
  have far := Active.column_core (c := c) v (by omega) bd.le p
  have away {i : Fin n} (ne : offset q i ≠ offset q p) :
      Disjoint (a.U.column c b p) (a.U.privatePath c b i) :=
    (a.U.private_dis (by omega) bd.le fun e => ne (congrArg _ e.symm)).mono_left
      fun _ m => Set.mem_insert_of_mem _ m
  have rot : (a.U.wheel c).rim ~r Depth.Strip.two (x.pin true z)
      (F.U₂ ++ x.rung.box.b :: (x.A ++ x.rung.box.c :: F.O₂)) (x.pin false z)
      (F.O₁ ++ x.pin false m :: ((F.O₀ ++ x.rung.box.r :: (x.A' ++ x.rung.box.a :: F.U₀)) ++
        x.pin true m :: F.U₁)) := pins_rim (by omega) (by omega) hk
  have gap := (a.U.wheel c).between_inner q lo' hi'
    (by rw [s.pin_at x.upper (by omega)]; exact Extract.gate_block (by omega) (by omega) _)
    (by rw [s.pin_at x.lower (by omega)]; exact Extract.gate_block (by omega) (by omega) _) rot
  refine ⟨keep,Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr ⟨?_,far⟩,
    Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr ⟨?_,?_⟩,?_⟩⟩⟩
  · exact Set.disjoint_left.mpr fun w m r =>
      Set.disjoint_left.mp far m (old ⟨r,x.core (core m)⟩)
  · refine Set.disjoint_left.mpr fun w m r => Set.disjoint_left.mp (away lo.ne) m (y.p₂ ?_)
    exact y.sectors.meet.subset ⟨r,sub m⟩
  · exact column_middle (by omega) cb bd.le hk core (.inl gap)
  refine Set.disjoint_left.mpr fun w m r => Set.disjoint_left.mp (away hi.ne') m (y.p₃ ?_)
  exact y.sectors.roll.meet.subset ⟨sub m,r⟩

/-- Here the two bars may be compared from two different cuts. -/
theorem column_out {q q' p : Fin n}
    (lo : offset q (x.row.y (s.slot (m+1))) < offset q p)
    (hi : offset q p < offset q (x.row.x (s.slot (m+1))))
    (lo' : offset q' (x.row.y (s.slot m)) < offset q' p)
    (hi' : offset q' p < offset q' (x.row.x (s.slot m))) :
    a.U.privatePath c b p ⊆ y.out.sheet.face ∧
      Disjoint (a.U.column c b p) (S ∪ g.core ∪ y.midSet) := by
  have zr := s.zr
  have mz := s.middle
  have fit := v.band_zone u.nest o a.robust (by omega : 1 ≤ c) cb bd.le
  have keep : a.U.privatePath c b p ⊆ y.out.sheet.face := fun w m =>
    (sector_keep (o := q) y.out y.sectors.roll.roll.roll.split fit (by omega) cb bd.le
      y.p₄ y.p₁ lo hi m).2.1
  have sub : a.U.column c b p ⊆ y.out.sheet.face := fun w m => keep (.inr m)
  have core := sub.trans (sector_core _ y.sectors.roll.roll.roll.split)
  have far := Active.column_core (c := c) v (by omega) bd.le p
  have away {i : Fin n} (ne : offset q i ≠ offset q p) :
      Disjoint (a.U.column c b p) (a.U.privatePath c b i) :=
    (a.U.private_dis (by omega) bd.le fun e => ne (congrArg _ e.symm)).mono_left
      fun _ m => Set.mem_insert_of_mem _ m
  have rot : (a.U.wheel c).rim ~r Depth.Strip.two (x.pin false m)
      (F.O₀ ++ x.rung.box.r :: (x.A' ++ x.rung.box.a :: F.U₀)) (x.pin true m)
      (F.U₁ ++ x.pin true z :: ((F.U₂ ++ x.rung.box.b :: (x.A ++ x.rung.box.c :: F.O₂)) ++
        x.pin false z :: F.O₁)) := by
    have := pins_rim (F := F) (by omega) (by omega) hk
    refine this.trans ?_
    simpa [Depth.Strip.four,Depth.Strip.two] using List.isRotated_append
      (l := x.pin true z :: ((F.U₂ ++ x.rung.box.b :: (x.A ++ x.rung.box.c :: F.O₂)) ++
        x.pin false z :: F.O₁))
      (l' := x.pin false m :: ((F.O₀ ++ x.rung.box.r :: (x.A' ++ x.rung.box.a :: F.U₀)) ++
        x.pin true m :: F.U₁))
  have gap := (a.U.wheel c).between_inner q' lo' hi'
    (by rw [s.pin_at x.lower (by omega)]; exact Extract.gate_block (by omega) (by omega) _)
    (by rw [s.pin_at x.upper (by omega)]; exact Extract.gate_block (by omega) (by omega) _) rot
  refine ⟨keep,Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr ⟨?_,far⟩,
    Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr ⟨?_,?_⟩,?_⟩⟩⟩
  · exact Set.disjoint_left.mpr fun w m r =>
      Set.disjoint_left.mp far m (old ⟨r,x.core (core m)⟩)
  · refine Set.disjoint_left.mpr fun w m r => Set.disjoint_left.mp (away hi.ne') m (y.p₁ ?_)
    exact y.sectors.roll.roll.roll.meet.subset ⟨sub m,r⟩
  · exact column_middle (by omega) cb bd.le hk core (.inr gap)
  refine Set.disjoint_left.mpr fun w m r => Set.disjoint_left.mp (away lo.ne) m (y.p₄ ?_)
  exact y.sectors.roll.roll.meet.subset ⟨r,sub m⟩

end Sectors
end Crest

#print axioms Active.column_core
#print axioms column_block
#print axioms four_gaps
#print axioms Crest.pins_rim
#print axioms Crest.column_middle
#print axioms Crest.column_into
#print axioms Crest.column_out
end GNRS.Tiles
