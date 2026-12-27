import Proofs.Combinatorics.GNRSOpeningEdges
import Proofs.Combinatorics.GNRSSurgeryShapeTwin

/-!
# The surface step after a planar strip

The compressed cell is advanced in one step. The new surface contains the
disk beyond row b and the long strip, and has two openings in place of
one. All that is left of the cell is the common society of the two rings.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Column Depth Depth.Surface Round Flat Flat.Channel Flat.Channel.Fan
open Steiner Bend Strip Function

universe u
variable {V : Type u} [Fintype V] {G H : SimpleGraph V} {S Z W K : Set V} {q m₀ t : ℕ} {i : Fin q}
  {f : Fin q → List V} {cell : Fin q → Set V} {net : Fin q → SimpleGraph V}
  {A : Surface S (Set.range f) m₀} {n d c b k room m z δ : ℕ}
  {a : Active (net i) (cell i) Z (f i) n d} {D : Column.Rotation a.P}
  {h : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel b).rim}

/-- The old surface meets the compressed cell only in the disk that is
added to it. -/
theorem Base.old (base : Base t G S Z A cell net i W K H) (u : a.Cuts D)
    (tr : Shrink (net i) (cell i) W K) (ok : Narrow G (net i) (cell i) Z) (hb : 0 < b)
    (bd : b < d) (core : g.core ⊆ K) : S ∩ K ⊆ g.core := by
  have m := base.sys.meet i
  rw [update_self] at m
  rw [m]
  exact (u.pressed_collar tr ok hb bd g core).ring.inside

namespace Crest
variable {x : Extract a h W K true k room} {s : Fan.Selection x.w x.l m z (x.l+k+1) δ}
  {F : x.Cut m z} (y : Crest x g s F)

theorem glued (fr : x.Framed) (base : Base t G S Z A cell net i W K H) (u : a.Cuts D) (o : Oriented a.U c h)
    (v : Oriented a.U b g) (ok : Narrow G (net i) (cell i) Z) (hc : 1 ≤ c) (cb : c < b)
    (bd : b < d) (ro : Ring y.outGraph y.outSet (nearOut x) y.bareOut)
    (ri : Ring y.inGraph y.inSet (nearIn x) y.bareIn) :
    ∃ C : Surface (S ∪ g.core ∪ y.midSet) (Set.range ![y.bareOut,y.bareIn] ∪ others f i) (m₀+1),
      Strip.Separate y.bareOut y.bareIn ∧
      Disjoint (S ∪ g.core ∪ y.midSet) (Z ∪ W) ∧
      Advance (A.reindex (others_eq f i)) K (pressed (net i) (cell i) W K) C y.cell ∅ y.graph ∧
      Window (S ∪ g.core ∪ y.midSet) y.cell (Set.range ![y.bareOut,y.bareIn]) (others f i) := by
  have core : g.core ⊆ K := (core_mono u o v hc cb bd.le).trans x.core
  have old := base.old u x.trim ok (by omega) bd core
  have msub := y.mid_sub x.core
  obtain ⟨B,-,-,-,edges⟩ := slide_row u x.trim ok (by omega) bd g core base
  have win := base.sys.window i
  rw [update_self] at win
  obtain ⟨sep,C,ed⟩ := y.opened B u o v hc cb bd.le (fun p r => old ⟨r.1,msub r.2⟩)
    (fun p r e r' => win.off p r e (msub r'))
  have two : Set.range ![y.bareOut,y.bareIn] = {y.bareOut,y.bareIn} := by
    ext L; simp [or_comm]
  have csub := y.cell_sub ro ri
  have rims : exposed {y.bareOut,y.bareIn} ⊆ S ∪ g.core ∪ y.midSet := by
    rw [exposed_two]
    exact Set.union_subset
      (Strip.listed C (.inl (.inl rfl)) ((by decide : 2 ≤ 3).trans sep.long))
      (Strip.listed C (.inl (.inr rfl)) ((by decide : 2 ≤ 3).trans sep.tall))
  -- The clean part: kept vertices are neither deleted nor exceptional.
  have live : ∀ p ∈ g.core ∪ y.midSet, p ∉ Z ∪ W := by
    have in' : g.core ∪ y.midSet ⊆ K := Set.union_subset core msub
    refine fun p m r => r.elim (fun e => ?_) (Set.disjoint_left.mp x.trim.off (in' m))
    have far {q} (m : q ∈ h.core) : q ∉ Z := Set.disjoint_left.mp h.flat.clean m.1
    rcases m with m | (m | m) | m
    · exact Set.disjoint_left.mp g.flat.clean m.1 e
    · exact far (sector_core _ y.sectors.split m) e
    · exact Set.disjoint_left.mp (x.strip_live fr) (F.middle_sub m) e
    exact far (sector_core _ y.sectors.roll.roll.split m) e
  refine ⟨C.reindex (by rw [two]),sep,?_,?_,?_⟩
  · rw [Set.union_assoc,Set.disjoint_union_left]
    exact ⟨base.clean,Set.disjoint_left.mpr live⟩
  · refine ⟨fun p r => .inl (.inl r),?_,csub,Set.empty_subset _,?_,?_,?_⟩
    · rintro p ((r | r) | r)
      · exact .inl r
      · exact .inr (core r)
      exact .inr (msub r)
    · intro p r
      rcases y.covers cb bd.le r with (r | r) | r
      · exact .inl (.inl (.inl (.inr r)))
      · exact .inl (.inl (.inr r))
      exact .inl (.inr r)
    · exact fun p r e => (ed p r).mpr (.inl ((edges p r).mpr (.inl e)))
    intro p _ r _ e
    rcases y.all_edges ro ri u ok hc cb bd.le e with (e | e) | e
    · exact .inl ((ed p r).mpr (.inl ((edges p r).mpr (.inr e))))
    · exact .inl ((ed p r).mpr (.inr e))
    exact .inr e
  rw [two]
  refine ⟨?_,fun p r e r' => win.off p r e (csub r')⟩
  apply Set.Subset.antisymm
  · rw [exposed_two]
    rintro p ⟨(r | r) | r,l⟩
    · exact (y.core_cell ro ri u o v hc cb bd.le ⟨old ⟨r,csub l⟩,l⟩).1
    · exact (y.core_cell ro ri u o v hc cb bd.le ⟨r,l⟩).1
    exact y.mid_cell ro ri ⟨r,l⟩
  refine Set.subset_inter rims ?_
  rw [exposed_two]
  exact Set.union_subset (ro.swap.inside.trans fun _ r => .inl (.inr r))
    (ri.swap.inside.trans fun _ r => .inr r)

end Crest

#print axioms Base.old
#print axioms Crest.glued
end GNRS.Tiles
