module

public import Proofs.Combinatorics.GNRSCappingMeet
public import Proofs.Combinatorics.GNRSChannelRingAround

/-!
# The new protected ring of a crosscap

The ring consists of two sectors and the two outer pieces of the strip.
Its horizontal paths pass each piece once. In the first gap they are
taken from the old channel, together with the old columns between the
two sides of the strip. These columns are the columns of the new
channel.
-/

@[expose] public section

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

/-- `Tiled.around_four` with any name for the graph of the ring. -/
theorem Tiled.around_named {V : Type*} [Finite V] {G H J K R' : SimpleGraph V}
    {a b c d e f g h : V} {U W O L X M Y A N B I P : List V} {q k : ℕ}
    {S T D E : Set V} {x y z w : ℕ → V} {R : Tiled G S a U b W c O d L q k x y}
    (safe : R.Protected)
    (F : Traversal H T b X e M f Y c W.reverse q y z)
    (Q : Traversal J D e A g N h B f M.reverse q z w)
    (Z : Traversal K E g I a L.reverse d P h N.reverse q w x)
    (front : F.Tight) (back : Z.Tight)
    (one : S ∩ T = nodes (Depth.segment b W c))
    (two' : T ∩ D = nodes (Depth.segment e M f))
    (three : D ∩ E = nodes (Depth.segment g N h))
    (four' : S ∩ E = nodes (Depth.segment d L a))
    (odd : Disjoint S D) (even : Disjoint T E)
    (name : G ⊔ tile H T (Depth.Strip.four b X e M f Y c W.reverse) ⊔
      tile J D (Depth.Strip.four e A g N h B f M.reverse) ⊔
      tile K E (Depth.Strip.four g I a L.reverse d P h N.reverse) = R') :
    let S' := S ∪ T ∪ D ∪ E
    let lower := Depth.Strip.two a ((U ++ b :: X) ++ e :: A) g I
    let upper := Depth.Strip.two h (B ++ f :: (Y ++ c :: O)) d P
    Ring R' S' lower upper ∧ Biconnected R' S' ∧
    ∃ C : Channel R' k q, Crossing C S' (nodes lower) (nodes upper) ∧
      C.start = R.window.start ∧ C.stop = R.window.stop ∧ C.mid = R.window.mid ∧
      ∀ i ≤ q, nodes (C.wheel i).rim = nodes (R.rails.path i) ∪ nodes (F.rails.path i) ∪
        nodes (Q.rails.path i) ∪ nodes (Z.rails.path i) ∧
        ∀ j, R.window.block i j <+: (C.wheel i).block j := by
  subst name
  exact R.around_four safe F Q Z front back one two' three four' odd even

namespace Crown
variable {x : Extract a h W K false k room} {s : Fan.Selection x.w x.l m z (x.l+k+1) δ}
  {F : x.Cut m z} (y : Crown x g s F)

/-- The far sides of the two gaps, on row b and four half columns. -/
abbrev farOne := farSide a.U c b (x.row.x (s.slot (z-1))) (x.row.y (s.slot (m+1)))
  y.X₂ y.P₂ y.P₃ y.one
abbrev farTwo := farSide a.U c b (x.row.y (s.slot (z-1))) (x.row.x (s.slot (m+1)))
  y.X₄ y.P₄ y.P₁ y.two

/-- The graph and the vertices of the ring. -/
def ringGraph : SimpleGraph V :=
  sectorTile y.gap ⊔
    tile x.net F.A (Depth.Strip.four x.rung.box.r x.rung.Y x.rung.box.a F.U₀ (x.pin true m)
      F.P (x.pin false m) F.O₀.reverse.reverse) ⊔ sectorTile y.gap' ⊔
    tile x.net F.C (Depth.Strip.four x.rung.box.c x.rung.X.reverse x.rung.box.b F.U₂.reverse
      (x.pin true z) F.Q (x.pin false z) F.O₂.reverse)
def ringSet : Set V := y.gap.sheet.face ∪ F.A ∪ y.gap'.sheet.face ∪ F.C

/-- The circuit on the side of the remaining society. -/
abbrev near : List V := Depth.Strip.two x.rung.box.b
  ((x.A ++ x.rung.box.r :: x.rung.Y) ++ x.rung.box.a :: x.A'.reverse) x.rung.box.c
  x.rung.X.reverse

/-- The circuit on the side of the extended surface. -/
abbrev far : List V := Depth.Strip.two (x.pin false z)
  (y.farTwo.reverse ++ x.pin true m :: (F.P ++ x.pin false m :: y.farOne)) (x.pin true z) F.Q

theorem ring {width l : ℕ} (u : a.Cuts D) (o : Oriented a.U c h) (v : Oriented a.U b g)
    (hc : 2 ≤ c) (cb : c+δ < b) (bd : b < d) (pos : 0 < δ) (hw : 4 ≤ width)
    (lo : offset x.o (x.row.x (s.slot (x.l+k+1))) < l)
    (hi : l+width ≤ offset x.o (x.row.y (s.slot x.l))) :
    Ring y.ringGraph y.ringSet (near (x := x)) y.far ∧ Biconnected y.ringGraph y.ringSet ∧
    ∃ C : Channel y.ringGraph width δ,
      Crossing C y.ringSet (nodes (near (x := x))) (nodes y.far) ∧
      C.start = (fun e j => a.U.start (c+e) (pick x.o l j)) ∧
      C.stop = (fun e j => a.U.stop (c+e) (pick x.o l j)) ∧
      C.mid = (fun e j => a.U.mid (c+e) (pick x.o l j)) ∧
      (∀ i ≤ δ, ∀ j, (a.U.wheel (c+i)).block (pick x.o l j) <+: (C.wheel i).block j) ∧
      ∀ i ≤ δ, ∃ p q L, a.U.Arch x.o c i p q L ∧
        nodes (C.wheel i).rim ⊆ nodes L ∪ F.A ∪ y.gap'.sheet.face ∪ F.C := by
  have zr := s.zr
  have lm := s.lm
  have mz := s.middle
  have fit := v.band_zone u.nest o a.robust (by omega : 1 ≤ c) (by omega : c < b) bd.le
  have opp := s.increasing a.U (by omega : 1 ≤ c) (by omega : c+δ ≤ d) x.row x.up
  have pr : a.U.stop (c-1) (x.row.x (s.slot (x.l+k+1))) = x.rung.box.b := by
    rw [← s.pin_at x.upper le_rfl]; exact x.rung.b.symm
  have pr' : a.U.stop (c-1) (x.row.y (s.slot (x.l+k+1))) = x.rung.box.c := by
    rw [← s.pin_at x.lower le_rfl]; exact x.rung.c.symm
  have pl : a.U.stop (c-1) (x.row.x (s.slot x.l)) = x.rung.box.a := by
    rw [← s.pin_at x.upper (by omega)]; exact x.rung.a.symm
  have pl' : a.U.stop (c-1) (x.row.y (s.slot x.l)) = x.rung.box.r := by
    rw [← s.pin_at x.lower (by omega)]; exact x.rung.r.symm
  have pz : a.U.stop (c-1) (x.row.x (s.slot z)) = x.pin true z :=
    (s.pin_at x.upper (by omega)).symm
  have pz' : a.U.stop (c-1) (x.row.y (s.slot z)) = x.pin false z :=
    (s.pin_at x.lower (by omega)).symm
  have pm : a.U.stop (c-1) (x.row.x (s.slot m)) = x.pin true m :=
    (s.pin_at x.upper (by omega)).symm
  have pm' : a.U.stop (c-1) (x.row.y (s.slot m)) = x.pin false m :=
    (s.pin_at x.lower (by omega)).symm
  obtain ⟨R,safe,arch,bl,st,sp,mi⟩ := start_at opp.first y.gap y.one y.sectors.roll.split
    fit cb bd.le y.p₂ y.p₃ a.robust pos hw lo hi pz pr pl' pm'
  obtain ⟨Q₀,-⟩ := traversal_at opp.second y.gap' y.two y.sectors.roll.roll.roll.split fit cb
    bd.le y.p₄ y.p₁ a.robust pz' pr' pl pm
  have back : ∃ Q : Traversal y.gap'.sheet.graph y.gap'.sheet.face x.rung.box.a x.A'.reverse
      x.rung.box.c F.O₂ (x.pin false z) y.farTwo.reverse (x.pin true m) F.U₀.reverse δ
      (a.U.stop (c-1) ∘ (s.early x.row.x).rail) (a.U.stop (c-1) ∘ (s.late x.row.y).rail), True := by
    obtain ⟨Q,-,-⟩ := Q₀.flip
    rw [List.reverse_reverse] at Q
    exact ⟨Q,trivial⟩
  have left : ∃ L : Traversal x.net F.A x.rung.box.r x.rung.Y x.rung.box.a F.U₀ (x.pin true m)
      F.P (x.pin false m) F.O₀.reverse.reverse δ (a.U.stop (c-1) ∘ (s.early x.row.y).rail)
      (a.U.stop (c-1) ∘ (s.early x.row.x).rail), L.Tight := by
    rw [List.reverse_reverse]
    exact s.left_out x.upper x.lower F.left
  have right : ∃ J : Traversal x.net F.C x.rung.box.c x.rung.X.reverse x.rung.box.b F.U₂.reverse
      (x.pin true z) F.Q (x.pin false z) F.O₂.reverse δ
      (a.U.stop (c-1) ∘ (s.late x.row.y).rail) (a.U.stop (c-1) ∘ (s.late x.row.x).rail),
      J.Tight := by
    have := s.right_in x.upper x.lower F.right
    rwa [List.reverse_reverse] at this
  obtain ⟨Q,-⟩ := back
  obtain ⟨L,front⟩ := left
  obtain ⟨J,behind⟩ := right
  have even : Disjoint F.A F.C := F.apart
  have odd : Disjoint y.gap.sheet.face y.gap'.sheet.face := y.sectors.roll.opposite
  have three : y.gap'.sheet.face ∩ F.C =
      nodes (Depth.segment x.rung.box.c F.O₂ (x.pin false z)) 
    := y.gap'_right
  have eq : tile y.gap'.sheet.graph y.gap'.sheet.face (Depth.Strip.four x.rung.box.a
      x.A'.reverse x.rung.box.c F.O₂ (x.pin false z) y.farTwo.reverse (x.pin true m)
      F.U₀.reverse) = sectorTile y.gap' := by
    refine Eq.trans ?_ (sector_tile_at (U := a.U) (a := c) (b := b)
      (i := x.row.y (s.slot (z-1))) (j := x.row.x (s.slot (m+1))) (O := y.X₄) (P := y.P₄)
      (Q := y.P₁) y.two _ _)
    apply tile_same
    apply Depth.Surface.Same.symm
    have := Traversal.reflect (a := x.rung.box.c) (X := x.A') (b := x.rung.box.a) (W := F.U₀)
      (c := x.pin true m) (Y := y.farTwo) (d := x.pin false z) (L := F.O₂.reverse)
    simpa using this
  obtain ⟨r,bi,C',cr,e₁,e₂,e₃,e₄⟩ := Tiled.around_named (R' := y.ringGraph) safe L Q J front
    behind y.gap_left ((Set.inter_comm _ _).trans y.gap'_left) three y.gap_right odd even
    (by rw [eq]; rfl)
  refine ⟨r,bi,C',cr,e₁.trans st,e₂.trans sp,e₃.trans mi,fun i hi j => ?_,fun i hi => ?_⟩
  · rw [← bl i hi j]
    exact (e₄ i hi).2 j
  refine ⟨_,_,_,arch i hi,(e₄ i hi).1.subset.trans ?_⟩
  exact Set.union_subset_union (Set.union_subset_union (Set.union_subset_union_right _
    (L.rails.sub i hi)) (Q.rails.sub i hi)) (J.rails.sub i hi)

end Crown
end GNRS.Tiles
