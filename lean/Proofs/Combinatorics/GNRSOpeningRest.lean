import Proofs.Combinatorics.GNRSOpeningAside
import Proofs.Combinatorics.GNRSOpeningMeet
import Proofs.Combinatorics.GNRSClosingCrossChord
import Proofs.Combinatorics.GNRSSurgeryShapeTwin

/-!
# Routes with an end off the band

Assume that nothing was deleted. A route with an end off the band has
its other end off the band as well. It may still lead from one side of
the band to the other. It lies inside row c and avoids the middle piece
of the strip. The rest of the new surface meets the society of row c
only in that piece. So the kept part of the route lies in the common
society of the two rings, away from the new surface.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Column Depth Depth.Surface Round Flat Flat.Channel Flat.Channel.Fan
open Steiner Bend Strip Function

namespace Reach
variable {n : ℕ} {o v x y x' y' i : Fin n}

/-- A nested pair of chords read from another cut which also meets both
first ends before both second ends, in the same order. -/
theorem nest_turn (h₁ : clock o x < clock o x') (h₂ : clock o x' < clock o y')
    (h₃ : clock o y' < clock o y) (k₁ : clock v x < clock v x')
    (k₂ : clock v x' < clock v y') (k₃ : clock v x' < clock v y) :
    clock v y' < clock v y := by
  unfold clock at *
  split_ifs at * <;> omega

/-- A closed interval with its ends in the same order from both cuts. -/
theorem block_turn (h : clock o x < clock o x') (k : clock v x < clock v x') :
    (clock o x ≤ clock o i ∧ clock o i ≤ clock o x') ↔
      (clock v x ≤ clock v i ∧ clock v i ≤ clock v x') := by
  unfold clock at *
  split_ifs at * <;> omega

/-- The two blocks between two nested chords do not depend on the cut. -/
theorem blocks_turn (h₁ : clock o x < clock o x') (h₃ : clock o y' < clock o y)
    (k₁ : clock v x < clock v x') (k₂ : clock v x' < clock v y')
    (k₃ : clock v y' < clock v y) :
    ¬ ((clock o x ≤ clock o i ∧ clock o i ≤ clock o x') ∨
      (clock o y' ≤ clock o i ∧ clock o i ≤ clock o y)) ↔
    (clock v i < clock v x ∨ clock v y < clock v i) ∨
      (clock v x' < clock v i ∧ clock v i < clock v y') := by
  rw [block_turn h₁ k₁,block_turn h₃ k₃]
  omega

end Reach

universe u
variable {V : Type u} [Fintype V] {G E : SimpleGraph V} {M : List V} {T Z W K S : Set V}
  {n d c b k room m z δ : ℕ} {a : Active E T Z M n d} {D : Column.Rotation a.P}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel b).rim}

/-- The columns off the band are those not between its first and its
last bar. This does not depend on the cut from which the band is read. -/
theorem Extract.off_band (x : Extract a h W K true k room) (hk : 2 ≤ k) {v₀ : Fin n}
    (band : Bend.Row x.N v₀ k)
    (bx : ∀ t : Fin k, band.x t = x.row.x ⟨x.l+1+t,by have := x.last; omega⟩)
    (by' : ∀ t : Fin k, band.y t = x.row.y ⟨x.l+1+t,by have := x.last; omega⟩) (i : Fin n) :
    ¬ x.Mid (x.l+1) (x.l+k) (by have := x.last; omega) (by have := x.last; omega) i ↔
      Before v₀ band i ∨ Amid v₀ band i := by
  have last := x.last
  have down : band.Down := by
    intro t r tr
    have q : x.l+1+t < x.l+1+r := by have : t.val < r.val := tr; omega
    refine Reach.nest_turn (o := x.o) (x := band.x t) (x' := band.x r) ?_ ?_ ?_
      (band.first tr) (band.apart r r) (band.apart r t)
    · rw [bx,bx]; exact x.left_mono _ _ q
    · rw [bx,by']; exact x.left_right _ _
    rw [by',by']; exact x.right_anti _ _ q
  rw [before_iff band down (by omega),amid_iff band down (by omega)]
  have ex : band.x ⟨k-1,by omega⟩ = x.left (x.l+k) (by omega) :=
    (bx _).trans (congrArg x.row.x (Fin.ext (by simp only; omega)))
  have ey : band.y ⟨k-1,by omega⟩ = x.right (x.l+k) (by omega) :=
    (by' _).trans (congrArg x.row.y (Fin.ext (by simp only; omega)))
  have fx : band.x ⟨0,by omega⟩ = x.left (x.l+1) (by omega) := bx _
  have fy : band.y ⟨0,by omega⟩ = x.right (x.l+1) (by omega) := by' _
  have lt : (⟨0,by omega⟩ : Fin k) < ⟨k-1,by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
  have k₁ := band.first lt
  have k₂ := band.apart ⟨k-1,by omega⟩ ⟨k-1,by omega⟩
  have k₃ := down lt
  simp only [Function.comp_apply] at k₁ k₃
  rw [ex,ey,fx,fy]
  rw [ex,fx] at k₁
  rw [ex,ey] at k₂
  rw [ey,fy] at k₃
  exact Reach.blocks_turn (x.left_mono _ _ (by omega))
    (x.right_anti _ _ (by omega)) k₁ k₂ k₃

namespace Crest
variable {x : Extract a h W K true k room} {s : Fan.Selection x.w x.l m z (x.l+k+1) δ}
  {F : x.Cut m z} (y : Crest x g s F)

/-- The long strip meets the society of row c only in its middle piece. -/
theorem mid_society : y.midSet ∩ h.society ⊆ F.B := by
  rintro w ⟨(p | p) | p,q⟩
  · have r := Halo.common h ⟨sector_core _ y.sectors.split p,q⟩
    exact (y.top_middle.symm.subset ((sector_outer y.top y.sectors.split).subset ⟨p,r⟩)).2
  · exact p
  have r := Halo.common h ⟨sector_core _ y.sectors.roll.roll.split p,q⟩
  exact (y.low_middle.symm.subset
    ((sector_outer y.low y.sectors.roll.roll.split).subset ⟨p,r⟩)).2

/-- The field rest of the state with two openings. -/
theorem rest (u : a.Cuts D) (o : Oriented a.U c h) (v : Oriented a.U b g) (ok : Narrow G E T Z)
    (hc : 2 ≤ c) (cb : c < b) (bd : b < d) (old : S ∩ K ⊆ g.core) {v₀ : Fin n}
    (band : Bend.Row x.N v₀ k)
    (bx : ∀ t : Fin k, band.x t = x.row.x ⟨x.l+1+t,by have := x.last; omega⟩)
    (by' : ∀ t : Fin k, band.y t = x.row.y ⟨x.l+1+t,by have := x.last; omega⟩)
    (none : W = ∅) :
    ∀ p ∈ x.N, ∀ q ∈ p, (Before v₀ band q ∨ Amid v₀ band q) →
      (∀ r ∈ p, Before v₀ band r ∨ Amid v₀ band r) ∧
        x.B p ∩ K ⊆ y.cell \ (S ∪ g.core ∪ y.midSet) := by
  have sl := s.left
  have sm := s.middle
  have sr := s.right
  have last := x.last
  intro p hp q hq off
  have out := (x.off_band (by omega) band bx by' q).mpr off
  refine ⟨fun r hr => (x.off_band (by omega) band bx by' r).mp
    (x.out_all none u o ok (by omega) (by omega) (by omega) (by omega) (by omega) _ _
      hp hq out hr),?_⟩
  have miss := x.off_middle none u o ok (by omega) (by omega) (by omega) (by omega) (by omega)
    _ _ hp hq out (by omega) (by omega) F
  rintro w ⟨wB,wK⟩
  -- A route stays inside row c, and it meets the rim of row c in gates only.
  have soc : w ∈ h.society := by
    rcases (x.routes.route p hp).sub wB with r | ⟨j,rfl⟩
    · exact h.society_iff.mpr (.inl r)
    exact h.in_society (a.U.stop_rim (by omega) (by omega) j)
  have core : w ∉ g.core := fun r => (beyond (x := x) u o v (by omega) cb bd.le r).2 soc
  have mid : w ∉ y.midSet := fun r =>
    Set.disjoint_left.mp miss wB (y.mid_society ⟨r,soc⟩)
  have new : w ∉ S ∪ g.core ∪ y.midSet := by
    rintro ((r | r) | r)
    · exact core (old ⟨r,wK⟩)
    · exact core r
    exact mid r
  exact ⟨((y.covers cb bd.le wK).resolve_left fun r => r.elim core mid),new⟩

end Crest

#print axioms Reach.nest_turn
#print axioms Reach.block_turn
#print axioms Reach.blocks_turn
#print axioms Extract.off_band
#print axioms Crest.mid_society
#print axioms Crest.rest
end GNRS.Tiles
