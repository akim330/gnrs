import Proofs.Combinatorics.GNRSGluingSeam
import Proofs.Combinatorics.GNRSChannelRingLength
import Proofs.Combinatorics.GNRSChannelRingAround

/-!
# Sectors with named corners

The theorems on one sector name its corners by columns of the channel.
Here the corners may be any vertices known to be equal to those. This
avoids rewriting inside rows and paths when a sector is joined to a
piece of a strip, whose corners are named by its bars.
-/

noncomputable section
namespace GNRS.Tiles
open SimpleGraph List Disc Flat Flat.Channel Flat.Channel.Fan Column Round Depth.Strip

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {n N a b d l width : ℕ}
  {U : Channel G n N} {o i g h k t j : Fin n} {x y : ℕ → Fin n}
  {A B O I P Q : List V} {S : Set V} {D : Column.Rotation G}
  {C : Sheet D S (U.wheel a).rim} {H : Sheet D S (U.wheel b).rim}
  {z₁ u v w : V}

/-- The far side of a sector between two named corners. -/
abbrev farSide (U : Channel G n N) (a b : ℕ) (i j : Fin n) (O P Q : List V)
    (s : Span A z₁ u v w) : List V :=
  s.upper (U.start a i) (U.start a j) (U.stop (b-1) i) (U.stop (b-1) j) P.reverse Q O.reverse

theorem start_at (f : Layout U o a d x y i g h k t j)
    (r : C.Cuts H (U.start a i) (U.start a j) (U.stop (b-1) i) (U.stop (b-1) j) A B O I P Q)
    (s : Span A z₁ u v w) (cut : C.Split H r.sheet r.flip.sheet)
    (fit : U.band a (b-a) ⊆ C.zone H) (ab : a+d < b) (bd : b ≤ N)
    (west : nodes (Depth.segment (U.start a i) P (U.stop (b-1) i)) ⊆ U.privatePath a b i)
    (east : nodes (Depth.segment (U.start a j) Q (U.stop (b-1) j)) ⊆ U.privatePath a b j)
    (two : Biconnected G S) (pos : 0 < d) (hw : 4 ≤ width)
    (lo : offset o h < l) (hi : l+width ≤ offset o k)
    (hz : U.stop (a-1) g = z₁) (hu : U.stop (a-1) h = u) (hv : U.stop (a-1) k = v)
    (ht : U.stop (a-1) t = w) :
    ∃ M : Tiled (sectorTile r) r.sheet.face u s.lower v s.right w
        (farSide U a b i j O P Q s) z₁ s.left d width
        (U.stop (a-1) ∘ x) (U.stop (a-1) ∘ y),
      M.Protected ∧ (∀ e ≤ d, U.Arch o a e (x e) (y e) (M.rails.path e)) ∧
      (∀ e ≤ d, ∀ c, M.window.block e c = (U.wheel (a+e)).block (pick o l c)) ∧
      M.window.start = (fun e c => U.start (a+e) (pick o l c)) ∧
      M.window.stop = (fun e c => U.stop (a+e) (pick o l c)) ∧
      M.window.mid = (fun e c => U.mid (a+e) (pick o l c)) := by
  subst hz hu hv ht
  have m := f.start r s cut fit ab bd west east two pos hw lo hi
  rwa [marked_tile] at m

theorem traversal_at (f : Layout U o a d x y i g h k t j)
    (r : C.Cuts H (U.start a i) (U.start a j) (U.stop (b-1) i) (U.stop (b-1) j) A B O I P Q)
    (s : Span A z₁ u v w) (cut : C.Split H r.sheet r.flip.sheet)
    (fit : U.band a (b-a) ⊆ C.zone H) (ab : a+d < b) (bd : b ≤ N)
    (west : nodes (Depth.segment (U.start a i) P (U.stop (b-1) i)) ⊆ U.privatePath a b i)
    (east : nodes (Depth.segment (U.start a j) Q (U.stop (b-1) j)) ⊆ U.privatePath a b j)
    (two : Biconnected G S)
    (hz : U.stop (a-1) g = z₁) (hu : U.stop (a-1) h = u) (hv : U.stop (a-1) k = v)
    (ht : U.stop (a-1) t = w) :
    ∃ M : Traversal r.sheet.graph r.sheet.face u s.lower v s.right w
        (farSide U a b i j O P Q s) z₁ s.left d (U.stop (a-1) ∘ x) (U.stop (a-1) ∘ y),
      ∀ e ≤ d, U.Arch o a e (x e) (y e) (M.rails.path e) := by
  subst hz hu hv ht
  exact f.traversal r s cut fit ab bd west east two

omit [Fintype V] in
/-- The tile of a sector does not depend on where its rim starts. -/
theorem sector_tile_at (s : Span A z₁ u v w) (J : SimpleGraph V) (T : Set V) :
    tile J T (four u s.lower v s.right w (farSide U a b i j O P Q s) z₁ s.left) =
      tile J T (four (U.start a i) A (U.start a j) Q (U.stop (b-1) j) O.reverse
        (U.stop (b-1) i) P.reverse) :=
  tile_same J T (Depth.Surface.Same.symm (.inl (s.rotate (U.start a i) (U.start a j) (U.stop (b-1) i)
    (U.stop (b-1) j) P.reverse Q O.reverse)))

#print axioms start_at
#print axioms traversal_at
#print axioms sector_tile_at
end GNRS.Tiles
