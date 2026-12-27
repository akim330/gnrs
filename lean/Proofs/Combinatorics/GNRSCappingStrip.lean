import Proofs.Combinatorics.GNRSCappingRing

/-!
# The crosscap strip extended to row b

The middle piece of the strip and the two sectors at its ends form one
twisted strip which ends on row b. The rim obtained by gluing it to
row b is the far circuit of the new ring.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Column Depth Depth.Surface Round Flat Flat.Channel Steiner Bend Strip
open Flat.Channel.Fan

universe u
variable {V : Type u} [Fintype V] {E : SimpleGraph V} {M : List V} {T Z W K : Set V}
  {n d c b k room m z δ : ℕ} {a : Active E T Z M n d} {D : Column.Rotation a.P}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel b).rim}

namespace Crown
variable {x : Extract a h W K false k room} {s : Fan.Selection x.w x.l m z (x.l+k+1) δ}
  {F : x.Cut m z} (y : Crown x g s F)

/-- The right and the left side of the middle piece, prolonged on row c
up to the two sectors. -/
abbrev rightSide : List V := y.B₀ ++ x.pin true z :: (F.Q ++ x.pin false z :: y.D₀.reverse)
abbrev leftSide : List V :=
  y.B₁.reverse ++ x.pin false m :: (F.P.reverse ++ x.pin true m :: y.D₁)

/-- The graph and the vertices of the long strip. -/
def stripGraph : SimpleGraph V :=
  sectorTile y.top ⊔ tile x.net F.B F.middleBox.rim ⊔ sectorTile y.low
def stripSet : Set V := y.top.sheet.face ∪ F.B ∪ y.low.sheet.face

theorem strip : Row y.stripGraph y.stripSet
    (a.U.stop (b-1) (x.row.x (s.slot (m+1)))) y.X₁ (a.U.stop (b-1) (x.row.x (s.slot (z-1))))
    (Row.rail y.P₂.reverse (a.U.start c (x.row.x (s.slot (z-1)))) y.rightSide
      (a.U.start c (x.row.y (s.slot (z-1)))) y.P₄)
    (a.U.stop (b-1) (x.row.y (s.slot (z-1)))) y.X₃.reverse
    (a.U.stop (b-1) (x.row.y (s.slot (m+1))))
    (Row.rail y.P₃.reverse (a.U.start c (x.row.y (s.slot (m+1)))) y.leftSide
      (a.U.start c (x.row.x (s.slot (m+1)))) y.P₁) := by
  refine extend_twisted y.top a.robust y.low a.robust (T := F.B)
    (H := tile x.net F.B F.middleBox.rim) ?_ y.top_middle y.low_middle y.sectors.opposite
  obtain ⟨_,D₀,_,_,p,_⟩ := F.patches
  refine Disk.reorder (Row.single p) (.inl ?_)
  have low : F.O₁ = y.D₀.reverse ++ a.U.start c (x.row.y (s.slot (z-1))) ::
      (y.C.reverse ++ a.U.start c (x.row.y (s.slot (m+1))) :: y.B₁.reverse) := by
    have := congrArg List.reverse y.lower
    simpa using this
  change Depth.Strip.four (x.pin true m) F.U₁ (x.pin true z) F.Q (x.pin false z) F.O₁
    (x.pin false m) F.P.reverse ~r _
  rw [y.upper,low]
  have := List.isRotated_append (l := x.pin true m :: y.D₁)
    (l' := a.U.start c (x.row.x (s.slot (m+1))) :: (y.A ++
      a.U.start c (x.row.x (s.slot (z-1))) :: (y.B₀ ++ x.pin true z :: (F.Q ++
        x.pin false z :: (y.D₀.reverse ++ a.U.start c (x.row.y (s.slot (z-1))) ::
          (y.C.reverse ++ a.U.start c (x.row.y (s.slot (m+1))) :: (y.B₁.reverse ++
            x.pin false m :: F.P.reverse)))))))
  simpa [Depth.Strip.four] using this

/-- The rim left on row b after gluing the long strip. -/
abbrev bare : List V := Depth.Strip.four (a.U.stop (b-1) (x.row.x (s.slot (z-1)))) y.X₂
    (a.U.stop (b-1) (x.row.y (s.slot (m+1))))
    (Row.rail y.P₃.reverse (a.U.start c (x.row.y (s.slot (m+1)))) y.leftSide
      (a.U.start c (x.row.x (s.slot (m+1)))) y.P₁)
    (a.U.stop (b-1) (x.row.x (s.slot (m+1)))) y.X₄.reverse
    (a.U.stop (b-1) (x.row.y (s.slot (z-1))))
    (Row.rail y.P₂.reverse (a.U.start c (x.row.x (s.slot (z-1)))) y.rightSide
      (a.U.start c (x.row.y (s.slot (z-1)))) y.P₄).reverse

theorem far_bare : Same y.far y.bare := by
  refine Same.symm (.inr ?_)
  have := List.isRotated_append (l := y.P₂.reverse ++
      a.U.start c (x.row.x (s.slot (z-1))) :: (y.B₀ ++ x.pin true z :: F.Q))
    (l' := x.pin false z :: (y.D₀.reverse ++ a.U.start c (x.row.y (s.slot (z-1))) ::
      (y.P₄ ++ a.U.stop (b-1) (x.row.y (s.slot (z-1))) :: (y.X₄ ++
        a.U.stop (b-1) (x.row.x (s.slot (m+1))) :: (y.P₁.reverse ++
          a.U.start c (x.row.x (s.slot (m+1))) :: (y.D₁.reverse ++ x.pin true m ::
            (F.P ++ x.pin false m :: (y.B₁ ++ a.U.start c (x.row.y (s.slot (m+1))) ::
              (y.P₃ ++ a.U.stop (b-1) (x.row.y (s.slot (m+1))) :: (y.X₂.reverse ++
                [a.U.stop (b-1) (x.row.x (s.slot (z-1)))]))))))))))
  simpa [Depth.Strip.four,Depth.Strip.two,Span.upper,Row.rail] using this

theorem order_inner : (a.U.wheel b).rim ~r Depth.Strip.four
    (a.U.stop (b-1) (x.row.x (s.slot (m+1)))) y.X₁ (a.U.stop (b-1) (x.row.x (s.slot (z-1))))
    y.X₂ (a.U.stop (b-1) (x.row.y (s.slot (m+1)))) y.X₃
    (a.U.stop (b-1) (x.row.y (s.slot (z-1)))) y.X₄ := y.sectors.inner

end Crown

#print axioms Crown.strip
#print axioms Crown.far_bare
end GNRS.Tiles
