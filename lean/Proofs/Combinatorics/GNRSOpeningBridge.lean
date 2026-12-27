import Proofs.Combinatorics.GNRSOpeningRing
import Proofs.Combinatorics.GNRSGluingSystem

/-!
# The surface with two openings

The middle piece of the strip and the two sectors at its ends form a
longer strip, which ends on row b. Glue it to the surface that reaches
row b. The one opening becomes two, and the new circuits are the far
circuits of the two rings.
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

namespace Crest
variable {x : Extract a h W K true k room} {s : Fan.Selection x.w x.l m z (x.l+k+1) δ}
  {F : x.Cut m z} (y : Crest x g s F)

theorem top_middle : y.top.sheet.face ∩ F.B =
    nodes (Depth.segment (a.U.start c (x.row.x (s.slot (m+1)))) y.A
      (a.U.start c (x.row.x (s.slot (z-1))))) := by
  apply sector_meet y.top y.sectors.split
  · rw [h.sheet_core]
    exact (Set.inter_subset_inter_right _ F.middle_sub).trans (strip_rim x)
  refine Set.Subset.trans ?_ ((Set.Subset.trans Set.subset_union_left
    middle_seams.symm.subset).trans Set.inter_subset_left)
  rw [y.upper]
  intro v; simp [Depth.segment]; tauto

theorem low_middle : y.low.sheet.face ∩ F.B =
    nodes (Depth.segment (a.U.start c (x.row.y (s.slot (z-1)))) y.C
      (a.U.start c (x.row.y (s.slot (m+1))))) := by
  apply sector_meet y.low y.sectors.roll.roll.split
  · rw [h.sheet_core]
    exact (Set.inter_subset_inter_right _ F.middle_sub).trans (strip_rim x)
  refine Set.Subset.trans ?_ ((Set.Subset.trans Set.subset_union_right
    middle_seams.symm.subset).trans Set.inter_subset_left)
  rw [y.lower]
  intro v; simp [Depth.segment]; tauto

/-- The two sides of the middle piece, prolonged on row c up to the two
sectors. -/
abbrev rightSide : List V := y.B₀ ++ x.pin true z :: (F.Q ++ x.pin false z :: y.B₁)
abbrev leftSide : List V := y.D₀ ++ x.pin false m :: (F.P.reverse ++ x.pin true m :: y.D₁)

/-- The graph and the vertices of the long strip. -/
def midGraph : SimpleGraph V :=
  sectorTile y.top ⊔ tile x.net F.B F.middleBox.rim ⊔ sectorTile y.low
def midSet : Set V := y.top.sheet.face ∪ F.B ∪ y.low.sheet.face

theorem strip : Row y.midGraph y.midSet
    (a.U.stop (b-1) (x.row.x (s.slot (m+1)))) y.X₁ (a.U.stop (b-1) (x.row.x (s.slot (z-1))))
    (Row.rail y.P₂.reverse (a.U.start c (x.row.x (s.slot (z-1)))) y.rightSide
      (a.U.start c (x.row.y (s.slot (z-1)))) y.P₃)
    (a.U.stop (b-1) (x.row.y (s.slot (z-1)))) y.X₃
    (a.U.stop (b-1) (x.row.y (s.slot (m+1))))
    (Row.rail y.P₄.reverse (a.U.start c (x.row.y (s.slot (m+1)))) y.leftSide
      (a.U.start c (x.row.x (s.slot (m+1)))) y.P₁) := by
  refine extend_planar y.top a.robust y.low a.robust (T := F.B)
    (H := tile x.net F.B F.middleBox.rim) ?_ y.top_middle y.low_middle y.sectors.opposite
  obtain ⟨_,D₀,_,_,p,_⟩ := F.patches
  refine Disk.reorder (Row.single p) (.inl ?_)
  change Depth.Strip.four (x.pin true m) F.U₁ (x.pin true z) F.Q (x.pin false z) F.O₁
    (x.pin false m) F.P.reverse ~r _
  rw [y.upper,y.lower]
  have := List.isRotated_append (l := x.pin true m :: y.D₁)
    (l' := a.U.start c (x.row.x (s.slot (m+1))) :: (y.A ++
      a.U.start c (x.row.x (s.slot (z-1))) :: (y.B₀ ++ x.pin true z :: (F.Q ++
        x.pin false z :: (y.B₁ ++ a.U.start c (x.row.y (s.slot (z-1))) ::
          (y.C ++ a.U.start c (x.row.y (s.slot (m+1))) :: (y.D₀ ++
            x.pin false m :: F.P.reverse)))))))
  simpa [Depth.Strip.four] using this

/-- The two rims left on row b after gluing the long strip. -/
abbrev rimIn : List V := Depth.Strip.two (a.U.stop (b-1) (x.row.x (s.slot (z-1)))) y.X₂
    (a.U.stop (b-1) (x.row.y (s.slot (z-1))))
    (Row.rail y.P₂.reverse (a.U.start c (x.row.x (s.slot (z-1)))) y.rightSide
      (a.U.start c (x.row.y (s.slot (z-1)))) y.P₃).reverse
abbrev rimOut : List V := Depth.Strip.two (a.U.stop (b-1) (x.row.y (s.slot (m+1)))) y.X₄
    (a.U.stop (b-1) (x.row.x (s.slot (m+1))))
    (Row.rail y.P₄.reverse (a.U.start c (x.row.y (s.slot (m+1)))) y.leftSide
      (a.U.start c (x.row.x (s.slot (m+1)))) y.P₁).reverse

theorem same_in : Same y.rimIn y.bareIn := by
  refine Same.symm (.inr ?_)
  have := List.isRotated_append
    (l := F.Q.reverse ++ x.pin true z :: (y.B₀.reverse ++
      a.U.start c (x.row.x (s.slot (z-1))) :: y.P₂))
    (l' := a.U.stop (b-1) (x.row.x (s.slot (z-1))) :: (y.X₂ ++
      a.U.stop (b-1) (x.row.y (s.slot (z-1))) :: (y.P₃.reverse ++
        a.U.start c (x.row.y (s.slot (z-1))) :: (y.B₁.reverse ++ [x.pin false z]))))
  simpa [Depth.Strip.two,Span.upper,Row.rail] using this

theorem same_out : Same y.rimOut y.bareOut := by
  refine Same.symm (.inr ?_)
  have := List.isRotated_append
    (l := F.P ++ x.pin false m :: (y.D₀.reverse ++
      a.U.start c (x.row.y (s.slot (m+1))) :: y.P₄))
    (l' := a.U.stop (b-1) (x.row.y (s.slot (m+1))) :: (y.X₄ ++
      a.U.stop (b-1) (x.row.x (s.slot (m+1))) :: (y.P₁.reverse ++
        a.U.start c (x.row.x (s.slot (m+1))) :: (y.D₁.reverse ++ [x.pin true m]))))
  simpa [Depth.Strip.two,Span.upper,Row.rail] using this

/-- The long strip lies in the cell, and beyond row b only its two ends
are found. -/
theorem mid_sub (core : h.core ⊆ K) : y.midSet ⊆ K := by
  rintro v ((p|p)|p)
  · exact core (sector_core _ y.sectors.split p)
  · exact (x.rung.sub (F.middle_sub p)).1
  exact core (sector_core _ y.sectors.roll.roll.split p)

theorem mid_core (u : a.Cuts D) (o : Oriented a.U c h) (v : Oriented a.U b g) (hc : 1 ≤ c)
    (cb : c < b) (bd : b ≤ d) : g.core ∩ y.midSet =
    nodes (Depth.segment (a.U.stop (b-1) (x.row.x (s.slot (m+1)))) y.X₁
      (a.U.stop (b-1) (x.row.x (s.slot (z-1))))) ∪
    nodes (Depth.segment (a.U.stop (b-1) (x.row.y (s.slot (z-1)))) y.X₃
      (a.U.stop (b-1) (x.row.y (s.slot (m+1))))) := by
  have p := y.top.bottom_meet y.sectors.split
  have q := y.low.bottom_meet y.sectors.roll.roll.split
  rw [g.sheet_core] at p q
  have off : Disjoint g.core F.B := by
    rw [Set.disjoint_left]
    intro w hw hb
    have r := v.strict u.nest o hc cb bd hw
    exact r.2 (strip_rim x ⟨r.1,F.middle_sub hb⟩)
  rw [← p,← q,midSet,Set.inter_union_distrib_left,Set.inter_union_distrib_left,
    off.inter_eq,Set.union_empty,Set.inter_comm,Set.inter_comm g.core]

theorem opened {S : Set V} {q e : ℕ} {f : Fin q → List V} {i : Fin q}
    (B : Surface (S ∪ g.core) (Set.range (update f i (a.U.wheel b).rim)) e)
    (u : a.Cuts D) (o : Oriented a.U c h) (v : Oriented a.U b g) (hc : 1 ≤ c)
    (cb : c < b) (bd : b ≤ d) (old : S ∩ y.midSet ⊆ g.core)
    (off : ∀ p r, Rim (others f i) p r → p ∉ y.midSet) :
    Separate y.bareOut y.bareIn ∧
    ∃ B' : Surface (S ∪ g.core ∪ y.midSet) ({y.bareOut,y.bareIn} ∪ others f i) (e+1),
      ∀ p r, B'.Edge p r ↔ B.Edge p r ∨ y.midGraph.Adj p r := by
  have other : others (update f i (a.U.wheel b).rim) i = others f i := by
    unfold others
    exact Set.image_congr fun j hj => update_of_ne hj _ _
  have ord : Same (update f i (a.U.wheel b).rim i) (Depth.Strip.four
      (a.U.stop (b-1) (x.row.x (s.slot (m+1)))) y.X₁ (a.U.stop (b-1) (x.row.x (s.slot (z-1))))
      y.X₂ (a.U.stop (b-1) (x.row.y (s.slot (z-1)))) y.X₃
      (a.U.stop (b-1) (x.row.y (s.slot (m+1)))) y.X₄) := by
    rw [update_self]
    exact .inl y.sectors.inner
  have nd := y.sectors.inner.nodup_iff.mp (a.U.wheel b).neat
  have meet : (S ∪ g.core) ∩ y.midSet = g.core ∩ y.midSet := by
    rw [Set.union_inter_distrib_right]
    exact Set.union_eq_self_of_subset_left fun w m => ⟨old m,m.2⟩
  obtain ⟨sep,B',eq⟩ := (B.atHole i ord).open_flat y.strip nd
    (meet.trans (y.mid_core u o v hc cb bd)) (by rwa [other])
    (by simp [Row.rail]) (by simp [Row.rail])
  have swap : ({y.rimIn,y.rimOut} ∪ others (update f i (a.U.wheel b).rim) i : Set (List V)) =
      {y.rimOut,y.rimIn} ∪ others f i := by rw [Set.pair_comm,other]
  refine ⟨y.same_out.separate y.same_in ⟨sep.second,sep.first,sep.tall,sep.long,sep.apart.symm⟩,
    (B'.reindex swap).reorder (y.same_out.two y.same_in _),eq⟩

end Crest

#print axioms Crest.strip
#print axioms Crest.same_in
#print axioms Crest.same_out
#print axioms Crest.mid_core
#print axioms Crest.opened
end GNRS.Tiles
