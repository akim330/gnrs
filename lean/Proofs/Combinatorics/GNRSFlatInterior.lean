module

public import Proofs.Combinatorics.GNRSFlatProtect
public import Proofs.Combinatorics.GNRSFlatScreened
public import Proofs.Combinatorics.GNRSDiscEmbedding

/-!
# Extracting the disk containing the central rectangle

The four prescribed corner vertices need only be uncrossed in the
expanded clean window. The two-path theorem, projection to its planar
torso and the four-contact obstruction then yield a disk. All of the
central rectangle is strictly interior, while the entire outer ring
lies outside the disk.
-/

@[expose] public section

namespace GNRS.Flat.Layout
open SimpleGraph Disc Set

variable {V : Type*} [Finite V] {G : SimpleGraph V} {w h p s N : ℕ}
  {L : Layout w h p s N} {M : Mesh G w h} {i : Fin N} {Z : Set V} {f : Fin 4 → V}

theorem Corners.disk (C : L.Corners M i f) (clean : (L.layers M).Clean G Z i)
    (nc : NoCross G (L.patch M Z i) f) :
    ∃ (D : Set V) (m : ℕ) (g : Fin m → V), Disk G Z D g G ∧
      (L.layers M).zone 0 i ⊆ D \ range g ∧ Disjoint D (L.outer M Z i) := by
  obtain ⟨K,roots,kh,small,F,patch⟩ := nc.patch C.inj (C.in_patch clean) (by decide)
  have meet : (L.outer M Z i ∩ K).Nonempty :=
    ⟨f 0,C.in_outer clean 0,roots (mem_range_self 0)⟩
  have sub := ((L.layers M).mono (show 0 ≤ 7 by decide) (by decide) i).trans (patch_cells clean)
  exact cut_disk patch kh (L.outer_sub M Z i) (outer_conn clean) meet
    (hull_free _ _ _ _) (closed clean) sub (fun _ h => protect clean C roots small h)

/-- A disk in the original graph. The deletion cost does not
depend on the requested core dimensions. -/
theorem interior (L : Layout w h p s N) (M : Mesh G w h) (large : count p ≤ N)
    (avoid : ¬ Problem.Minor (completeGraph (Fin p)) G) :
    ∃ (Z D : Set V) (i : Fin N) (m : ℕ) (g : Fin m → V),
      Z.ncard ≤ exceptions p ∧ Disk G Z D g G ∧ (L.layers M).Clean G Z i ∧
      (L.layers M).zone 0 i ⊆ D \ range g ∧ Disjoint D (L.outer M Z i) := by
  obtain ⟨Z,i,f,h,clean,C,nc⟩ := L.screened M large avoid
  obtain ⟨D,m,g,disk,core,out⟩ := C.disk clean nc
  exact ⟨Z,D,i,m,g,h,disk,clean,core,out⟩

end GNRS.Flat.Layout
