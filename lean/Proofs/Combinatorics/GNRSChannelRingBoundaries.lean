import Proofs.Combinatorics.GNRSChannelRingWindow

/-!
# The lower and upper boundaries of an old sector

The lower boundary stays inside the narrowest interval of
columns on the original wheel. The upper boundary follows
two spare columns outside the widest interval and a later
wheel. Consequently it misses the entire sector reserved for
the new channel.
-/

namespace GNRS.Flat.Channel
open SimpleGraph Set Disc List Tiles

variable {V : Type*} {G : SimpleGraph V} {n D a b d r : ℕ}
  {o i j l u : Fin n} {x y : ℕ → Fin n} {U : Channel G n D}
  {P : List V} {X Y : Set V}

theorem sector_column (ab : a+d < b) {z : V} (hz : z ∈ U.sector o a d l u) :
    ∃ j, offset o l ≤ offset o j ∧ offset o j ≤ offset o u ∧ z ∈ U.column a b j := by
  obtain ⟨s,sd,j,lo,hi,w|⟨pos,m⟩⟩ := hz
  · exact ⟨j,lo,hi,a+s,by omega,by omega,.inl w⟩
  exact ⟨j,lo,hi,a+s-1,by omega,by omega,.inr m⟩

theorem sector_above (ab : a+d < b) (bd : b ≤ D) :
    Disjoint (U.sector o a d l u) (nodes (U.wheel b).rim) := by
  apply Set.disjoint_left.mpr
  intro z m t
  obtain ⟨j,_,_,h⟩ := sector_column ab m
  exact Set.disjoint_left.mp (U.column_rim bd j) h t

theorem sector_outside (ab : a+d < b) (bd : b ≤ D)
    (out : offset o i < offset o l ∨ offset o u < offset o i) :
    Disjoint (U.sector o a d l u) (U.privatePath a b i) := by
  apply Set.disjoint_left.mpr
  intro z m t
  obtain ⟨j,lo,hi,h⟩ := sector_column ab m
  have ne : j ≠ i := by rintro rfl; omega
  exact Set.disjoint_left.mp (U.private_dis (by omega) bd ne) (.inr h) t

/-- All the end columns may be used, including the last site
of the leftmost block and the first site of the rightmost. -/
theorem sector_bottom {z : V} (m : z ∈ (U.wheel a).run o (offset o l) (offset o u+1)) :
    z ∈ U.sector o a 0 l u := by
  obtain ⟨j,p,q,h⟩ := (U.wheel a).run_mem o (offset_lt o u) m
  exact ⟨0,le_rfl,j,p,by omega,U.core _ _ _ h⟩

theorem sector_rim : U.sector o a 0 l u ⊆ nodes (U.wheel a).rim := by
  rintro z ⟨r,hr,j,_,_,m⟩
  obtain rfl : r = 0 := by omega
  rw [begin_row] at m
  exact (U.wheel _).sub j m

/-- The upper side may have long horizontal extensions on the
old first wheel, provided these stay strictly beyond the extreme
selected blocks. -/
theorem sector_top (ab : a+d < b) (bd : b ≤ D)
    (inside : ∀ z ∈ Y, z ∈ (U.wheel b).rim ∨
      ∃ i, (offset o i < offset o l ∨ offset o u < offset o i) ∧
        z ∈ U.privatePath a b i) : Disjoint (U.sector o a d l u) Y := by
  apply Set.disjoint_left.mpr
  intro z m t
  rcases inside z t with w|⟨i,far,h⟩
  · exact Set.disjoint_left.mp (sector_above ab bd) m w
  exact Set.disjoint_left.mp (sector_outside ab bd far) m h

namespace Fan

variable (h : U.Fan o a d x y)
include h

theorem above_bottom (pos : 0 < r) (rd : r ≤ d) (p : U.Arch o a r (x r) (y r) P) :
    Disjoint (nodes P) (U.sector o a 0 (x 0) (y 0)) := by
  apply Set.disjoint_left.mpr
  rintro z hz ⟨s,hs,j,lo,hi,m⟩
  obtain ⟨t,tr,i,_,_,v,e⟩ := p.locate h.pos (h.depth rd) (h.order rd) hz
  have eq : i = j ∧ t = s := by
    by_contra bad
    exact Set.disjoint_left.mp (U.base_dis (h.depth (tr.trans rd))
      (h.depth (hs.trans (Nat.zero_le _))) (by grind)) v m
  obtain ⟨rfl,rfl⟩ := eq
  rcases e with rfl|rfl|⟨eq,_⟩
  · exact (h.left _ _ pos rd).not_ge lo
  · exact (h.right _ _ pos rd).not_ge hi
  omega

theorem shores (pos : 0 < r) (rd : r ≤ d) (p : U.Arch o a r (x r) (y r) P)
    (low : X ⊆ U.sector o a 0 (x 0) (y 0))
    (high : Disjoint (U.sector o a d (x d) (y d)) Y) : Disjoint (nodes P) (X ∪ Y) :=
  Set.disjoint_union_right.mpr
    ⟨(h.above_bottom pos rd p).mono_right low,high.mono_left (h.place rd p)⟩

/-- The full block of the designated interior column remains
on the corresponding rail at every level. -/
theorem central (rd : r ≤ d) (p : U.Arch o a r (x r) (y r) P)
    (lo : offset o (x 0) < offset o i) (hi : offset o i < offset o (y 0)) :
    nodes ((U.wheel (a+r)).block i) ⊆ nodes P := by
  obtain ⟨l,u⟩ := h.incl (Nat.zero_le r) rd
  intro z hz
  refine p.full.subset (Strip.arc_mem.mpr ⟨offset o i,by omega,by omega,?_⟩)
  rwa [spin_offset]

#print axioms above_bottom
#print axioms shores
#print axioms central
end Fan

#print axioms sector_column
#print axioms sector_above
#print axioms sector_outside
#print axioms sector_bottom
#print axioms sector_rim
#print axioms sector_top

end GNRS.Flat.Channel
