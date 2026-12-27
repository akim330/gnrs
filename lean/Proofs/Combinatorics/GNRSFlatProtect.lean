module

public import Proofs.Combinatorics.GNRSFlatCut
public import Proofs.Combinatorics.GNRSFlatOuter
public import Proofs.Combinatorics.GNRSFlatQuadrants

/-!
# The core is strictly inside the cut disk

A connection from the core to the outer band must meet every
intervening layer. A single discarded component meeting four of
these layers would have a distinct retained neighbor in each one.
This excludes both discarded exterior components and torso ports
from the entire central rectangle.
-/

@[expose] public section

namespace GNRS.Flat.Layout
open SimpleGraph Disc Set

variable {V : Type*} {G : SimpleGraph V} {w h p s N : ℕ}
  {L : Layout w h p s N} {M : Mesh G w h} {i : Fin N} {Z K B : Set V} {f : Fin 4 → V}
  {x y u v : V} {k m : ℕ} (clean : (L.layers M).Clean G Z i)

/-- One marked layer of the window. -/
def strip (L : Layout w h p s N) (M : Mesh G w h) (i : Fin N) (k : ℕ) :=
  (L.layers M).zone (k+1) i \ (L.layers M).zone k i

theorem strip_apart (lt : k < m) (hm : m ≤ 8) :
    Disjoint (L.strip M i k) (L.strip M i m) :=
  Set.disjoint_left.mpr (fun _ h g => g.2 ((L.layers M).mono lt hm i h.1))

/-- Each mark comes with its whole cell in that layer. -/
private theorem full_cell (hk : k < 8) (hu : u ∈ L.strip M i k) :
    ∃ x y, x < w ∧ y < h ∧ u ∈ M.cell x y ∧ M.cell x y ⊆ L.strip M i k := by
  obtain ⟨⟨x,y,lx,xr,ty,yb,cell⟩,off⟩ := hu
  have := L.cols (k := k+1) hk i
  have := L.rows (k := k+1) hk
  have xw : x < w := by omega
  have yh : y < h := by omega
  refine ⟨x,y,xw,yh,cell,?_⟩
  intro v hv
  refine ⟨M.sub_rect lx xr ty yb hv,?_⟩
  intro prev
  obtain ⟨l,r,t,b⟩ := L.locate M hk.le prev xw yh hv
  exact off (M.sub_rect l r t b cell)

include clean

/-- A connecting set with both endpoints adjoined must contain a
mark in its interior at each level from one to four. -/
private theorem through (hx : x ∈ (L.layers M).zone 0 i) (hy : y ∈ L.outer M Z i)
    (sub : B ⊆ L.patch M Z i)
    (conn : (G.induce (insert x (insert y B))).Connected)
    (hk : k < 4) : (B ∩ L.strip M i k).Nonempty := by
  have h7 : 7 ≤ 8 := by decide
  have xh := patch_cells clean ((L.layers M).mono (by decide) h7 i hx)
  have yh := L.outer_sub M Z i hy
  have free : Disjoint (L.patch M Z i) Z := hull_free _ _ _ _
  have path := free.mono_left (insert_subset xh (insert_subset yh sub))
  have xk := (L.layers M).mono (Nat.zero_le k) (by omega) i hx
  have start := mem_hull G M.marks xk (Set.disjoint_left.mp free xh)
  have remote {m : ℕ} (hm : m < 6) :
      y ∉ hull G M.marks Z ((L.layers M).zone m i) :=
    fun h => Set.disjoint_left.mp (outer_far clean hm) h hy
  obtain ⟨u,mem,where'⟩ := clean.step (show k < 8 by omega) conn path
    (Set.mem_insert _ _) start (.inr (.inl rfl)) (remote (by omega))
  rcases mem with rfl | rfl | hit
  · exact (where'.2 xk).elim
  · exact (remote (m := k+1) (by omega)
      (mem_hull _ _ where'.1 (Set.disjoint_left.mp free yh))).elim
  exact ⟨u,hit,where'⟩

variable [Finite V] (C : L.Corners M i f) (roots : range f ⊆ K)
  (small : Small G (L.patch M Z i) K)

include C roots small

/-- A mark in one of the four separating layers forces a retained
contact in that layer. -/
private theorem contact (hk : k < 4) (hu : u ∈ L.strip M i k)
    (hit : u ∈ part G (L.patch M Z i \ K) v) :
    (L.strip M i k ∩ ports G K (part G (L.patch M Z i \ K) v)).Nonempty := by
  obtain ⟨c,r,cw,rh,cell,sub⟩ := full_cell (by omega) hu
  have h6 : 6 ≤ 8 := by decide
  have in6 := (L.layers M).mono (show k+1 ≤ 6 by omega) h6 i hu.1
  obtain ⟨l,a,t,b⟩ := L.locate M h6 in6 cw rh cell
  obtain ⟨lc,cr,tr,rb⟩ := L.inner i l a t b
  obtain ⟨_,rw,_,bh⟩ := L.size i
  have kept : (M.cell c r ∩ K).Nonempty :=
    M.kept rw bh lc cr tr rb (patch_cells clean) small
      ⟨f 0,C.cell 0,roots (mem_range_self 0)⟩ ⟨f 1,C.cell 1,roots (mem_range_self 1)⟩
      ⟨f 2,C.cell 2,roots (mem_range_self 2)⟩ ⟨f 3,C.cell 3,roots (mem_range_self 3)⟩
  have inside := (M.sub_rect lc.le cr.le tr.le rb.le).trans (patch_cells clean)
  obtain ⟨z,hz,pz⟩ := part_contact inside (M.conn cw rh) kept cell hit
  exact ⟨z,sub hz,pz⟩

/-- Even a connection using just one discarded component cannot
reach the band. The component would touch the retained set four times. -/
theorem protect (hx : x ∈ (L.layers M).zone 0 i) :
    ¬ OneFlap G (L.patch M Z i) K (L.outer M Z i) x := by
  rintro ⟨y,hy,B,sub,bconn,conn⟩
  have hits (k) (hk : k < 4) := through clean hx hy (sub.trans sdiff_subset) conn hk
  obtain ⟨u,hu,_⟩ := hits 0 (by decide)
  have c := bconn ⟨u,hu⟩
  have site (k) (hk : k < 4) :
      (L.strip M i k ∩ ports G K (part G (L.patch M Z i \ K) u)).Nonempty := by
    obtain ⟨v,hv,mark⟩ := hits k hk
    exact contact clean C roots small hk mark (Via.along c sub hu hv)
  apply four_contacts small (sub hu) (site 0 (by decide)) (site 1 (by decide))
    (site 2 (by decide)) (site 3 (by decide))
  all_goals exact strip_apart (by decide) (by decide)

end GNRS.Flat.Layout
