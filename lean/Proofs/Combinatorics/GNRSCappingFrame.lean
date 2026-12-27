module

public import Proofs.Combinatorics.GNRSCappingRim
public import Proofs.Combinatorics.GNRSGluingSpan
public import Proofs.Combinatorics.GNRSCylinderQuadrants
public import Proofs.Combinatorics.GNRSCylinderSheets
public import Proofs.Combinatorics.GNRSChannelRingSpacing
public import Proofs.Combinatorics.GNRSChannelRingRowChoice
public import Proofs.Combinatorics.GNRSTilesActiveCuts

/-!
# The four sectors around a crosscap strip

The strip ends on row c. It is divided by the bars m and z. The annulus
between rows c and b is divided by four radial paths next to these
bars. Two opposite sectors extend the middle of the strip to row b. The
other two, together with the two outer pieces of the strip, will form
the new protected ring. This file only collects the names of all parts
and shows that they exist.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Column Depth Depth.Surface Round Flat Flat.Channel Steiner Bend Strip

universe u
variable {V : Type u} [Fintype V] {E : SimpleGraph V} {M : List V} {T Z W K : Set V}
  {n d c b k room m z δ : ℕ} {a : Active E T Z M n d} {D : Column.Rotation a.P}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel b).rim}

/-- The graph of the society inside row c. -/
abbrev Extract.net {rev : Bool} (_ : Extract a h W K rev k room) : SimpleGraph V :=
  pressed h.rest (T ∩ h.society) W (K ∩ h.society)

abbrev Extract.Cut {rev : Bool} (x : Extract a h W K rev k room) (m z : ℕ) :=
  Division x.net x.rung.T (x.rung.box.box x.rung.X x.rung.Y) x.l (x.l+k+1) m z x.pin x.bar

/-- Names for all parts of the rims of rows c and b. -/
structure Crown (x : Extract a h W K false k room)
    (g : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel b).rim)
    (s : Fan.Selection x.w x.l m z (x.l+k+1) δ) (F : x.Cut m z) where
  A : List V
  C : List V
  B₀ : List V
  B₁ : List V
  D₀ : List V
  D₁ : List V
  X₁ : List V
  X₂ : List V
  X₃ : List V
  X₄ : List V
  P₁ : List V
  P₂ : List V
  P₃ : List V
  P₄ : List V
  upper : F.U₁ = D₁ ++ a.U.start c (x.row.x (s.slot (m+1))) ::
    (A ++ a.U.start c (x.row.x (s.slot (z-1))) :: B₀)
  lower : F.O₁.reverse = B₁ ++ a.U.start c (x.row.y (s.slot (m+1))) ::
    (C ++ a.U.start c (x.row.y (s.slot (z-1))) :: D₀)
  sectors : (h.sheet a.robust).Sectors (g.sheet a.robust)
    (a.U.start c (x.row.x (s.slot (m+1)))) (a.U.start c (x.row.x (s.slot (z-1))))
    (a.U.start c (x.row.y (s.slot (m+1)))) (a.U.start c (x.row.y (s.slot (z-1))))
    (a.U.stop (b-1) (x.row.x (s.slot (m+1)))) (a.U.stop (b-1) (x.row.x (s.slot (z-1))))
    (a.U.stop (b-1) (x.row.y (s.slot (m+1)))) (a.U.stop (b-1) (x.row.y (s.slot (z-1))))
    A (B₀ ++ x.pin true z :: (F.U₂ ++ x.rung.box.b :: (x.A ++ x.rung.box.r ::
        (F.O₀.reverse ++ x.pin false m :: B₁)))) C
      (D₀ ++ x.pin false z :: (F.O₂.reverse ++ x.rung.box.c :: (x.A' ++ x.rung.box.a ::
        (F.U₀ ++ x.pin true m :: D₁)))) X₁ X₂ X₃ X₄ P₁ P₂ P₃ P₄
  p₁ : nodes (Depth.segment (a.U.start c (x.row.x (s.slot (m+1)))) P₁
    (a.U.stop (b-1) (x.row.x (s.slot (m+1))))) ⊆
      a.U.privatePath c b (x.row.x (s.slot (m+1)))
  p₂ : nodes (Depth.segment (a.U.start c (x.row.x (s.slot (z-1)))) P₂
    (a.U.stop (b-1) (x.row.x (s.slot (z-1))))) ⊆
      a.U.privatePath c b (x.row.x (s.slot (z-1)))
  p₃ : nodes (Depth.segment (a.U.start c (x.row.y (s.slot (m+1)))) P₃
    (a.U.stop (b-1) (x.row.y (s.slot (m+1))))) ⊆
      a.U.privatePath c b (x.row.y (s.slot (m+1)))
  p₄ : nodes (Depth.segment (a.U.start c (x.row.y (s.slot (z-1)))) P₄
    (a.U.stop (b-1) (x.row.y (s.slot (z-1))))) ⊆
      a.U.privatePath c b (x.row.y (s.slot (z-1)))

theorem Extract.crown (x : Extract a h W K false k room) (u : a.Cuts D)
    (o : Oriented a.U c h) (v : Oriented a.U b g) (hc : 2 ≤ c) (cb : c < b) (bd : b < d)
    (hk : 2 ≤ k) (s : Fan.Selection x.w x.l m z (x.l+k+1) δ) (F : x.Cut m z) :
    Nonempty (Crown x g s F) := by
  have lm := s.lm
  have mz := s.middle
  have zr := s.zr
  have ij : offset x.o (x.row.x (s.slot (m+1))) < offset x.o (x.row.x (s.slot (z-1))) :=
    offset_mono _ (x.row.first (s.before (by omega) (by omega)))
  have jk : offset x.o (x.row.x (s.slot (z-1))) < offset x.o (x.row.y (s.slot (m+1))) :=
    offset_mono _ (x.row.apart _ _)
  have kt : offset x.o (x.row.y (s.slot (m+1))) < offset x.o (x.row.y (s.slot (z-1))) :=
    offset_mono _ (x.up (s.before (by omega) (by omega)))
  obtain ⟨A,B,C,B',X₁,X₂,X₃,X₄,P₁,P₂,P₃,P₄,w,p₁,p₂,p₃,p₄⟩ :=
    v.quadrants u.nest o a.robust hc cb bd ij jk kt
  obtain ⟨B₀,B₁,D₀,D₁,e₁,e₂,rfl,rfl⟩ := x.cap_rim (by omega) (by omega) hk s F w.outer
  exact ⟨⟨A,C,B₀,B₁,D₀,D₁,X₁,X₂,X₃,X₄,P₁,P₂,P₃,P₄,e₁,e₂,w,p₁,p₂,p₃,p₄⟩⟩
end GNRS.Tiles
