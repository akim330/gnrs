import Proofs.Combinatorics.GNRSOpeningCell
import Proofs.Combinatorics.GNRSOpeningReachColumn
import Proofs.Combinatorics.GNRSSurgeryShapeTwin

/-!
# The columns off the band reach the two new openings

The strip is glued on row b. Each of the two new circuits consists of
an arc of the rim of row b and of a part which avoids the whole region
beyond row b. The columns before the band have their gates on the outer
arc, those between its two banks on the inner arc. The outer arc passes
the cut v₀. We therefore start reading the outer circuit at the gate of
v₀. Then on both circuits the gates are met in the order of the clock.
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

namespace Crest
variable {x : Extract a h W K true k room} {s : Fan.Selection x.w x.l m z (x.l+k+1) δ}
  {F : x.Cut m z} (y : Crest x g s F)

/-- The part of the outer circuit off row b, from its first to its last gate. -/
abbrev backOut : List V := y.P₁.reverse ++ a.U.start c (x.row.x (s.slot (m+1))) ::
  (y.D₁.reverse ++ x.pin true m :: (F.P ++ x.pin false m :: (y.D₀.reverse ++
    a.U.start c (x.row.y (s.slot (m+1))) :: y.P₄)))
abbrev backIn : List V := y.P₃.reverse ++ a.U.start c (x.row.y (s.slot (z-1))) ::
  (y.B₁.reverse ++ x.pin false z :: (F.Q.reverse ++ x.pin true z :: (y.B₀.reverse ++
    a.U.start c (x.row.x (s.slot (z-1))) :: y.P₂)))

/-- The inner circuit, read from its first gate. -/
abbrev readIn : List V := Depth.segment (a.U.stop (b-1) (x.row.x (s.slot (z-1)))) y.X₂
  (a.U.stop (b-1) (x.row.y (s.slot (z-1)))) ++ y.backIn

theorem read_in : Same y.bareIn y.readIn := by
  refine .inr ?_
  have := List.isRotated_append
    (l := F.Q.reverse ++ x.pin true z :: (y.B₀.reverse ++
      a.U.start c (x.row.x (s.slot (z-1))) :: y.P₂))
    (l' := a.U.stop (b-1) (x.row.x (s.slot (z-1))) :: (y.X₂ ++
      a.U.stop (b-1) (x.row.y (s.slot (z-1))) :: (y.P₃.reverse ++
        a.U.start c (x.row.y (s.slot (z-1))) :: (y.B₁.reverse ++ [x.pin false z]))))
  simpa [readIn,Depth.Strip.two,Span.upper,Depth.segment] using this

/-- The outer circuit, read from an entry e of its arc on row b. -/
theorem read_out {I J : List V} {e : V} (cut : y.X₄ = I ++ e :: J) :
    Same y.bareOut ((e :: (J ++ [a.U.stop (b-1) (x.row.x (s.slot (m+1)))])) ++ (y.backOut ++
      a.U.stop (b-1) (x.row.y (s.slot (m+1))) :: I)) := by
  refine .inr ?_
  have := List.isRotated_append
    (l := F.P ++ x.pin false m :: (y.D₀.reverse ++
      a.U.start c (x.row.y (s.slot (m+1))) :: (y.P₄ ++
        a.U.stop (b-1) (x.row.y (s.slot (m+1))) :: I)))
    (l' := e :: (J ++ a.U.stop (b-1) (x.row.x (s.slot (m+1))) :: (y.P₁.reverse ++
        a.U.start c (x.row.x (s.slot (m+1))) :: (y.D₁.reverse ++ [x.pin true m]))))
  simpa [Depth.Strip.two,Span.upper,cut] using this

section Off
variable (u : a.Cuts D) (o : Oriented a.U c h) (v : Oriented a.U b g) (hc : 1 ≤ c)
  (cb : c < b) (bd : b ≤ d)
include u o v hc cb bd

/-- Neither row c nor the strip meets the region beyond row b. -/
theorem beyond_row {w : V} (m : w ∈ (a.U.wheel c).rim ∨ w ∈ x.rung.T) : w ∉ g.core := by
  intro q
  have r := v.strict u.nest o hc cb bd q
  exact r.2 (m.elim id fun t => strip_rim x ⟨r.1,t⟩)

theorem back_out {w : V} (hw : w ∈ y.backOut) : w ∉ g.core := by
  have ring {t} (q : t ∈ Depth.Strip.four _ _ _ _ _ _ _ _) : t ∉ g.core :=
    beyond_row (x := x) u o v hc cb bd (.inl (y.sectors.outer.mem_iff.mpr q))
  have away {t} (q : t ∈ (h.sheet a.robust).face \ (nodes (a.U.wheel c).rim ∪
      (g.sheet a.robust).face)) : t ∉ g.core := by
    rw [← g.sheet_core a.robust]
    exact fun r => q.2 (.inr r)
  have path (q : w ∈ F.P) : w ∉ g.core :=
    beyond_row (x := x) u o v hc cb bd (.inr (F.middle_sub (F.middle.frame.inside (by
      change w ∈ Depth.Strip.four _ _ _ _ _ _ _ _
      simp [Depth.Strip.four,q]))))
  simp only [mem_append,mem_cons,mem_reverse] at hw
  rcases hw with q|rfl|q|rfl|q|rfl|q|rfl|q
  · exact away (y.sectors.first.inside q)
  · exact ring (by simp [Depth.Strip.four])
  · exact ring (by simp [Depth.Strip.four,q])
  · exact ring (by simp [Depth.Strip.four])
  · exact path q
  · exact ring (by simp [Depth.Strip.four])
  · exact ring (by simp [Depth.Strip.four,q])
  · exact ring (by simp [Depth.Strip.four])
  exact away (y.sectors.fourth.inside q)

theorem back_in {w : V} (hw : w ∈ y.backIn) : w ∉ g.core := by
  have ring {t} (q : t ∈ Depth.Strip.four _ _ _ _ _ _ _ _) : t ∉ g.core :=
    beyond_row (x := x) u o v hc cb bd (.inl (y.sectors.outer.mem_iff.mpr q))
  have away {t} (q : t ∈ (h.sheet a.robust).face \ (nodes (a.U.wheel c).rim ∪
      (g.sheet a.robust).face)) : t ∉ g.core := by
    rw [← g.sheet_core a.robust]
    exact fun r => q.2 (.inr r)
  have path (q : w ∈ F.Q) : w ∉ g.core :=
    beyond_row (x := x) u o v hc cb bd (.inr (F.middle_sub (F.middle.frame.inside (by
      change w ∈ Depth.Strip.four _ _ _ _ _ _ _ _
      simp [Depth.Strip.four,q]))))
  simp only [mem_append,mem_cons,mem_reverse] at hw
  rcases hw with q|rfl|q|rfl|q|rfl|q|rfl|q
  · exact away (y.sectors.third.inside q)
  · exact ring (by simp [Depth.Strip.four])
  · exact ring (by simp [Depth.Strip.four,q])
  · exact ring (by simp [Depth.Strip.four])
  · exact path q
  · exact ring (by simp [Depth.Strip.four])
  · exact ring (by simp [Depth.Strip.four,q])
  · exact ring (by simp [Depth.Strip.four])
  exact away (y.sectors.second.inside q)

end Off

/-- The field reach of the state with two openings, for the row b on
which the strip is glued. -/
theorem reach (u : a.Cuts D) (o : Oriented a.U c h) (v : Oriented a.U b g)
    (hc : 2 ≤ c) (cb : c < b) (bd : b < d) (old : S ∩ K ⊆ g.core) {v₀ : Fin n}
    (band : Bend.Row x.N v₀ k)
    (bx : ∀ t : Fin k, band.x t = x.row.x ⟨x.l+1+t,by have := x.last; omega⟩)
    (by' : ∀ t : Fin k, band.y t = x.row.y ⟨x.l+1+t,by have := x.last; omega⟩) :
    ∃ R : Fin 2 → List V, Same y.bareOut (R 0) ∧ Same y.bareIn (R 1) ∧
      (∀ p, Before v₀ band p → a.U.stop (b-1) p ∈ R 0) ∧
      (∀ p, Amid v₀ band p → a.U.stop (b-1) p ∈ R 1) ∧
      (∀ p, (Before v₀ band p ∨ Amid v₀ band p) → a.U.privatePath c b p ⊆ y.cell ∧
        Disjoint (a.U.column c b p) (S ∪ g.core ∪ y.midSet)) ∧
      ∀ j p q, a.U.stop (b-1) p ∈ R j → a.U.stop (b-1) q ∈ R j → clock v₀ p < clock v₀ q →
        List.Sublist [a.U.stop (b-1) p,a.U.stop (b-1) q] (R j) := by
  have sl := s.left
  have sm := s.middle
  have sr := s.right
  have hk : 2 ≤ k := by omega
  have gate (i) : a.U.stop (b-1) i ∈ (a.U.wheel b).block i := a.U.stop_block (by omega) bd.le i
  have deep (i) : a.U.stop (b-1) i ∈ g.core := g.rim ((a.U.wheel b).sub i (gate i))
  -- The bars used by the two cuts belong to the band.
  have at_x {j} (lo : x.l < j) (hi : j ≤ x.l+k) :
      ∃ t, band.x t = x.row.x (s.slot j) ∧ band.y t = x.row.y (s.slot j) := by
    have e : (⟨x.l+1+(j-x.l-1),by have := x.last; omega⟩ : Fin x.w) = s.slot j :=
      Fin.ext (by rw [s.value (by omega)]; simp only; omega)
    exact ⟨⟨j-x.l-1,by omega⟩,(bx _).trans (congrArg x.row.x e),
      (by' _).trans (congrArg x.row.y e)⟩
  -- A column before the band lies over the outer gap of every bar.
  have before {p j} (B : Before v₀ band p) (lo : x.l < j) (hi : j ≤ x.l+k) :
      clock v₀ p < clock v₀ (x.row.x (s.slot j)) ∨
        clock v₀ (x.row.y (s.slot j)) < clock v₀ p := by
    obtain ⟨t,e,f⟩ := at_x lo hi
    exact e ▸ f ▸ B.imp (fun f => f t) fun f => f t
  have amid {p j} (B : Amid v₀ band p) (lo : x.l < j) (hi : j ≤ x.l+k) :
      offset v₀ (x.row.x (s.slot j)) < offset v₀ p ∧
        offset v₀ p < offset v₀ (x.row.y (s.slot j)) := by
    obtain ⟨t,e,f⟩ := at_x lo hi
    exact e ▸ f ▸ ⟨offset_mono v₀ (B t).1,offset_mono v₀ (B t).2⟩
  have xy {i j} (li : x.l < i) (hi : i ≤ x.l+k) (lj : x.l < j) (hj : j ≤ x.l+k) :
      clock v₀ (x.row.x (s.slot i)) < clock v₀ (x.row.y (s.slot j)) := by
    obtain ⟨t,e,-⟩ := at_x li hi
    obtain ⟨r,-,f⟩ := at_x lj hj
    exact e ▸ f ▸ band.apart t r
  have xx {i j} (li : x.l < i) (ij : i < j) (hj : j ≤ x.l+k) :
      clock v₀ (x.row.x (s.slot i)) < clock v₀ (x.row.x (s.slot j)) := by
    have e : ∀ q, (lo : x.l < q) → (hi : q ≤ x.l+k) →
        band.x ⟨q-x.l-1,by omega⟩ = x.row.x (s.slot q) := fun q lo hi =>
      (bx _).trans (congrArg x.row.x (Fin.ext (by rw [s.value (by omega)]; simp only; omega)))
    rw [← e i li (by omega),← e j (by omega) hj]
    exact band.first (Fin.mk_lt_mk.mpr (by omega))
  -- The outer arc of row b contains the gates of all columns before the band, and that of v₀.
  have rimO : (a.U.wheel b).rim ~r Depth.Strip.two
      (a.U.stop (b-1) (x.row.y (s.slot (m+1)))) y.X₄ (a.U.stop (b-1) (x.row.x (s.slot (m+1)))) _ :=
    y.out.inner
  have rimI : (a.U.wheel b).rim ~r Depth.Strip.two
      (a.U.stop (b-1) (x.row.x (s.slot (z-1)))) y.X₂ (a.U.stop (b-1) (x.row.y (s.slot (z-1)))) _ :=
    y.into.inner
  have onO {p} (q : clock v₀ p < clock v₀ (x.row.x (s.slot (m+1))) ∨
      clock v₀ (x.row.y (s.slot (m+1))) < clock v₀ p) : a.U.stop (b-1) p ∈ y.X₄ := by
    have t := Reach.swing (xy (by omega) (by omega) (by omega) (by omega)) q
    exact (a.U.wheel b).between_inner _ t.1 t.2 (gate _) (gate _) rimO (gate p)
  have cut : clock v₀ v₀ < clock v₀ (x.row.x (s.slot (m+1))) :=
    (clock_min _ _).trans_lt (xx (i := x.l+1) (by omega) (by omega) (by omega))
  obtain ⟨I,J,e⟩ := List.append_of_mem (onO (.inl cut))
  have rot : (a.U.wheel b).rim ~r a.U.stop (b-1) v₀ :: ((J ++
      [a.U.stop (b-1) (x.row.x (s.slot (m+1)))]) ++ ((y.X₁ ++
        a.U.stop (b-1) (x.row.x (s.slot (z-1))) :: (y.X₂ ++
          a.U.stop (b-1) (x.row.y (s.slot (z-1))) :: y.X₃)) ++
            a.U.stop (b-1) (x.row.y (s.slot (m+1))) :: I)) := by
    refine rimO.trans ?_
    rw [e]
    simpa [Depth.Strip.two] using List.isRotated_append
      (l := a.U.stop (b-1) (x.row.y (s.slot (m+1))) :: I)
      (l' := a.U.stop (b-1) v₀ :: (J ++ a.U.stop (b-1) (x.row.x (s.slot (m+1))) :: (y.X₁ ++
        a.U.stop (b-1) (x.row.x (s.slot (z-1))) :: (y.X₂ ++
          a.U.stop (b-1) (x.row.y (s.slot (z-1))) :: y.X₃))))
  let R₀ := (a.U.stop (b-1) v₀ :: (J ++ [a.U.stop (b-1) (x.row.x (s.slot (m+1)))])) ++
    (y.backOut ++ a.U.stop (b-1) (x.row.y (s.slot (m+1))) :: I)
  refine ⟨![R₀,y.readIn],y.read_out e,y.read_in,fun p B => ?_,fun p B => ?_,fun p B => ?_,?_⟩
  · have q := onO (before B (by omega) (by omega))
    rw [e] at q
    change _ ∈ R₀
    simp only [R₀,mem_append,mem_cons] at q ⊢
    tauto
  · obtain ⟨lo,hi⟩ := amid B (j := z-1) (by omega) (by omega)
    have q := (a.U.wheel b).between_inner _ lo hi (gate _) (gate _) rimI (gate p)
    exact mem_append_left _ (mem_cons_of_mem _ (mem_append_left _ q))
  · rcases B with B | B
    · obtain ⟨lo,hi⟩ := Reach.swing (xy (i := m+1) (j := m+1) (by omega) (by omega) (by omega)
        (by omega)) (before B (by omega) (by omega))
      -- Bar m lies before bar m+1, so it is still further from the gap.
      obtain ⟨lo',hi'⟩ := Reach.swing (xy (i := m) (j := m) (by omega) (by omega) (by omega)
        (by omega)) (before B (by omega) (by omega))
      have t := y.column_out u o v hc cb bd hk old lo hi lo' hi'
      exact ⟨t.1.trans fun _ m => .inl (.inr (.inl m)),t.2⟩
    obtain ⟨lo,hi⟩ := amid B (j := z-1) (by omega) (by omega)
    obtain ⟨lo',hi'⟩ := amid B (j := z) (by omega) (by omega)
    have t := y.column_into u o v hc cb bd hk old lo hi lo' hi'
    exact ⟨t.1.trans fun _ m => .inr (.inl m),t.2⟩
  refine Fin.forall_fin_two.mpr ⟨fun p q hp hq lt => ?_,fun p q hp hq lt => ?_⟩
  · -- Off the arc, the outer circuit has no gate. Drop the rest of row b, then insert the back.
    have here {i} (r : a.U.stop (b-1) i ∈ R₀) : a.U.stop (b-1) i ∈
        (a.U.stop (b-1) v₀ :: (J ++ [a.U.stop (b-1) (x.row.x (s.slot (m+1)))])) ++
          a.U.stop (b-1) (x.row.y (s.slot (m+1))) :: I := by
      rcases mem_append.mp r with r | r
      · exact mem_append_left _ r
      exact mem_append_right _ ((mem_append.mp r).resolve_left fun r =>
        y.back_out u o v (by omega) cb bd.le r (deep i))
    have ord := Reach.gate_order (a.U.wheel b) gate rot lt
    have part := Reach.pair_restrict (rot.nodup_iff.mp (a.U.wheel b).neat)
      (((List.Sublist.refl _).append (sublist_append_right ..)).cons_cons _) (here hp) (here hq) ord
    change _ <+ R₀
    exact part.trans (((List.Sublist.refl _).append (sublist_append_right ..)).cons_cons _)
  have here {i} (r : a.U.stop (b-1) i ∈ y.readIn) := (mem_append.mp r).resolve_right fun r =>
    y.back_in u o v (by omega) cb bd.le r (deep i)
  exact (Reach.gate_arc (a.U.wheel b) gate (xy (by omega) (by omega) (by omega) (by omega)) rimI lt
    (here hp) (here hq)).trans (sublist_append_left ..)

end Crest

#print axioms Crest.read_in
#print axioms Crest.read_out
#print axioms Crest.beyond_row
#print axioms Crest.back_out
#print axioms Crest.back_in
#print axioms Crest.reach
end GNRS.Tiles
