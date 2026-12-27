import Proofs.Combinatorics.GNRSFlatBand
import Proofs.Combinatorics.GNRSFlatCorners

/-!
# The outer ring of a clean patch

All edges leaving the patch, apart from those to the exceptional
vertices, start in the hull of the outer ring. This hull is connected
and is separated from the core by at least four marked layers.
-/

namespace GNRS.Flat.Layout
open SimpleGraph Disc Set

variable {V : Type*} {G : SimpleGraph V} {w h p s N : ℕ}
  (L : Layout w h p s N) (M : Mesh G w h) (Z : Set V) (i : Fin N)

/-- The band includes the four prescribed corner vertices. -/
def ring := (L.layers M).zone 7 i \ (L.layers M).zone 6 i

/-- The exterior part that will be removed from the patch. -/
def outer := hull G M.marks Z (L.ring M i)

theorem outer_sub : L.outer M Z i ⊆ L.patch M Z i := hull_mono _ _ _ sdiff_subset

theorem inner {x y} (lx : L.left 6 i ≤ x) (xr : x ≤ L.right 6 i)
    (ty : L.top 6 ≤ y) (yb : y ≤ L.bot 6) :
    L.left 7 i < x ∧ x < L.right 7 i ∧ L.top 7 < y ∧ y < L.bot 7 := by
  have hk : 6 < 8 := by decide
  have := L.west hk i
  have := L.east hk i
  have := L.north hk
  have := L.south hk
  simp only [show 6+1 = 7 by decide] at *
  omega

theorem ring_conn : (G.induce (L.ring M i)).Connected := by
  have ⟨lr,_⟩ := L.cols (show 6 ≤ 8 by decide) i
  have ⟨_,tb,_⟩ := L.rows (show 6 ≤ 8 by decide)
  have ⟨_,rw,_,bh⟩ := L.size i
  exact M.band_conn rw bh (L.inner i le_rfl lr le_rfl tb).1 lr
    (L.inner i lr le_rfl le_rfl tb).2.1 (L.inner i lr le_rfl le_rfl tb).2.2.1
    tb (L.inner i lr le_rfl tb le_rfl).2.2.2

variable {L M Z i} (clean : (L.layers M).Clean G Z i)
  {f : Fin 4 → V} {k : ℕ}

include clean

theorem patch_cells : (L.layers M).zone 7 i ⊆ L.patch M Z i := fun _ h =>
  mem_hull G _ h (Set.disjoint_left.mp clean.clear ((L.layers M).mono (by decide) le_rfl i h))

theorem ring_outer : L.ring M i ⊆ L.outer M Z i := fun _ h =>
  mem_hull G _ h (Set.disjoint_left.mp (hull_free _ _ _ _) (patch_cells clean h.1))

theorem outer_conn : (G.induce (L.outer M Z i)).Connected :=
  hull_conn (L.ring_conn M i)
    (clean.clear.mono_left (sdiff_subset.trans ((L.layers M).mono (by decide) le_rfl _)))

theorem Corners.in_outer (C : L.Corners M i f) (j) : f j ∈ L.outer M Z i := by
  apply ring_outer clean
  refine ⟨C.inside j,?_⟩
  intro h
  have := L.size i
  have := L.corner i j
  obtain ⟨lx,xr,ty,yb⟩ := L.locate M (show 6 ≤ 8 by decide) h (by omega) (by omega) (C.cell j)
  have u := L.inner i lx xr ty yb
  unfold cx at u
  split at u <;> omega

/-- If a vertex is not in the outer hull, its generating mark in
the patch must lie in the level-six rectangle. -/
theorem closed : ∀ u ∈ L.patch M Z i, u ∉ L.outer M Z i →
    ∀ v ∉ Z, G.Adj u v → v ∈ L.patch M Z i := by
  rintro u ⟨x,hx,ax⟩ out v free e
  let A := L.layers M
  have h : x ∈ A.zone 6 i := by_contra fun n => out ⟨x,⟨hx,n⟩,ax⟩
  have prev : u ∈ hull G M.marks Z (A.zone 6 i) := ⟨x,h,ax⟩
  by_cases inside : v ∈ hull G M.marks Z (A.zone 6 i)
  · exact hull_mono _ _ _ (A.mono (show 6 ≤ 7 by decide) (by decide) _) inside
  have mark := (clean.guard 6 (by decide)).exit prev e free inside
  exact patch_cells clean mark.1

/-- A common unmarked attachment would give a jump across the next
buffer. -/
theorem outer_far (hk : k < 6) :
    Disjoint (hull G M.marks Z ((L.layers M).zone k i)) (L.outer M Z i) := by
  apply Set.disjoint_left.mpr
  rintro v ⟨x,hx,ax⟩ ⟨y,⟨hy,out⟩,ay⟩
  have mark := (L.layers M).marked i ((L.layers M).mono (by decide) le_rfl _ hy)
  have meet := (clean.guard k (by omega)).meet hx mark ax ay
  exact out ((L.layers M).mono hk (by decide) i meet)

#print axioms ring_conn
#print axioms outer_conn
#print axioms Corners.in_outer
#print axioms closed
#print axioms outer_far

end GNRS.Flat.Layout
