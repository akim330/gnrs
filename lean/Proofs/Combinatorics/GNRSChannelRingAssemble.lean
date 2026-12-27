import Proofs.Combinatorics.GNRSChannelRingClip
import Proofs.Combinatorics.GNRSChannelRingTop
import Proofs.Combinatorics.GNRSChannelRingFirst
import Proofs.Combinatorics.GNRSChannelRingReflect

/-!
# Assembling the sector patch with its marked sides

The cut determines which edges survive. The marked positions
determine a new reading of the rim. The surface patch and the
rail system use the same tile graph after this rotation.
-/

namespace GNRS.Flat.Channel
open SimpleGraph Set Disc List Tiles Round Depth.Strip

variable {V : Type*} {G : SimpleGraph V} {n D a b d : ℕ}
  {U : Channel G n D} {o i g h k t j : Fin n} {x y : ℕ → Fin n}
  {A B O I P Q : List V} {S : Set V}

/-- The sector perimeter read starting at the inner left pin. -/
abbrev markedRim (U : Channel G n D) (a b : ℕ) (i j : Fin n) (O P Q : List V)
    (s : U.SpanAt a A g h k t) :=
  four (U.stop (a-1) h) s.lower (U.stop (a-1) k) s.right (U.stop (a-1) t)
    (U.sectorTop a b i j O P Q s) (U.stop (a-1) g) s.left

theorem marked_rotation (s : U.SpanAt a A g h k t) :
    U.sectorRim a b i j A O P Q ~r U.markedRim a b i j O P Q s :=
  s.rotate _ _ _ _ _ _ _

theorem marked_tile (s : U.SpanAt a A g h k t) (J : SimpleGraph V) (T : Set V) :
    tile J T (U.markedRim a b i j O P Q s) = tile J T (U.sectorRim a b i j A O P Q) :=
  (tile_same J T (.inl (marked_rotation s))).symm

variable [Fintype V] {D₀ : Column.Rotation G}
  {C : Sheet D₀ S (U.wheel a).rim} {H : Sheet D₀ S (U.wheel b).rim}
  (r : C.Cuts H (U.start a i) (U.start a j) (U.stop (b-1) i) (U.stop (b-1) j) A B O I P Q)
  (s : U.SpanAt a A g h k t)

theorem marked_patch (two : Biconnected G S) :
    ∃ F, Disc.Patch r.sheet.graph r.sheet.face (U.markedRim a b i j O P Q s) F := by
  obtain ⟨F,e⟩ := r.sheet.patch two
  exact ⟨F,e.rotate (marked_rotation s)⟩

namespace Fan.Layout

variable (f : Layout U o a d x y i g h k t j)
  (cut : C.Split H r.sheet r.flip.sheet)
  (fit : U.band a (b-a) ⊆ C.zone H)
  (ab : a+d < b) (bd : b ≤ D)
  (west : nodes (Depth.segment (U.start a i) P (U.stop (b-1) i)) ⊆ U.privatePath a b i)
  (east : nodes (Depth.segment (U.start a j) Q (U.stop (b-1) j)) ⊆ U.privatePath a b j)

include f cut fit ab bd west east

/-- All marked positions satisfy the required incidence conditions
in the reduced graph, including the portions of the two old rims. -/
theorem assemble :
    Tile U.thin o a b d x y r.sheet.graph r.sheet.face
      (U.sectorCore a b r.sheet.face r.flip.sheet.face)
      (U.stop (a-1) h) s.lower (U.stop (a-1) k) s.right
      (U.stop (a-1) t) (U.sectorTop a b i j O P Q s) (U.stop (a-1) g) s.left := by
  have old : a < b := by omega
  have keep := fun u (l : offset o i < offset o u) (v : offset o u < offset o j) =>
    sector_keep r cut fit f.fan.pos old bd west east l v
  refine ⟨f.fan.thin,ab,bd,fun _ m => m.2.1,?_,?_,?_,?_,?_,?_,?_⟩
  · change tile U.sparse _ (U.markedRim a b i j O P Q s) ≤
      tile r.sheet.graph _ (U.markedRim a b i j O P Q s)
    rw [marked_tile,marked_tile]
    exact sector_edges r cut fit old bd
  · intro u l v
    rw [U.thin_private (by omega) bd]
    exact keep u (f.left.trans_le l) (v.trans_lt f.right)
  · rw [U.thin_rim (by omega)]
    exact f.seams r.outer s old keep
  · intro u m
    rw [U.thin_pin]
    exact f.first r.outer s m
  · intro u m
    rw [U.thin_pin]
    exact f.last r.outer s m
  · rw [U.thin_sector (by omega)]
    exact f.low r.outer s
  rw [U.thin_sector f.fan.room]
  exact f.high r.outer r.inner s ab bd west east

#print axioms assemble

end Fan.Layout

#print axioms marked_rotation
#print axioms marked_tile
#print axioms marked_patch
end GNRS.Flat.Channel
