import Proofs.Combinatorics.GNRSCappingInside
import Proofs.Combinatorics.GNRSGluingRoutesForms
import Proofs.Combinatorics.GNRSJoiningOrder
import Proofs.Combinatorics.GNRSOpeningEdges

/-!
# The pattern beside the new cell of a crosscap

The strip gives no deleted or exceptional vertices to the new surface.
The bars strictly inside the middle piece are prolonged by the parent's
columns to row e. They form a crosscap. Its marks lie on both sides of
the block of columns used by the new channel. We cut the circle just
before this block, so that all marks come after it.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Column Depth Depth.Surface Round Flat Flat.Channel
open Flat.Channel.Fan Steiner Bend Strip

universe u
variable {V : Type u} [Fintype V] {E : SimpleGraph V} {M : List V} {T Z W K : Set V}
  {n d c b e k room m z δ κ width l₀ : ℕ} {a : Active E T Z M n d} {D : Column.Rotation a.P}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel b).rim}
  {l : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim}

namespace Extract
variable (x : Extract a h W K false k room)

/-- No vertex of the strip is exceptional. -/
theorem strip_clean (fr : x.Framed) : Disjoint x.rung.T Z := by
  have edge {v w : V} (e : x.net.Adj v w) : v ∉ Z :=
    pressed_live (F := h.rest) (fun p q (e : h.rest.Adj p q) => e.2.1) e
  rw [Set.disjoint_left]
  intro v m
  have f := x.rung.ladder.frame
  by_cases rim : v ∈ nodes (x.rung.box.box x.rung.X x.rung.Y).rim
  · have nd : (Depth.Strip.four x.rung.box.a x.rung.box.U x.rung.box.b x.rung.X x.rung.box.c
        x.rung.box.O x.rung.box.r x.rung.Y).Nodup := f.nd
    have ends : x.rung.box.b ≠ x.rung.box.c ∧ x.rung.box.r ≠ x.rung.box.a := by
      simp [Depth.Strip.four,nodup_append] at nd
      grind
    have clean : ∀ v ∈ x.rung.box.seams, v ∉ Z := fun v s =>
      Set.disjoint_left.mp h.flat.clean (h.rim (x.rung.meet.symm.subset s).2).1
    have cases : v ∈ x.rung.box.seams ∨ v ∈ Depth.segment x.rung.box.b x.rung.X x.rung.box.c ∨
        v ∈ Depth.segment x.rung.box.r x.rung.Y x.rung.box.a := by
      change v ∈ nodes (Depth.Strip.four x.rung.box.a x.rung.box.U x.rung.box.b x.rung.X
        x.rung.box.c x.rung.box.O x.rung.box.r x.rung.Y) at rim
      simp [Depth.Strip.four,Corners.seams,Depth.segment] at rim ⊢
      tauto
    rcases cases with s | s | s
    · exact clean v s
    · obtain ⟨w,e⟩ := line_live fr.right ends.1 s
      exact edge e
    obtain ⟨w,e⟩ := line_live fr.left ends.2 s
    exact edge e
  have p := f.robust {v} (Set.singleton_subset_iff.mpr ⟨m,rim⟩) ⟨v,rfl⟩
  obtain ⟨w,-,u,rfl,e⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt (lt_trans (by decide) p))
  exact edge e.symm

end Extract

namespace Crown
variable {x : Extract a h W K false k room} {s : Fan.Selection x.w x.l m z (x.l+k+1) δ}
  {F : x.Cut m z} (y : Crown x g s F)

/-- The new part of the surface is neither deleted nor exceptional. -/
theorem added_clean (fr : x.Framed) (u : a.Cuts D) (o : Oriented a.U c h) (v : Oriented a.U b g)
    (hc : 1 ≤ c) (cb : c < b) (bd : b ≤ d) : Disjoint (g.core ∪ y.stripSet) (Z ∪ W) := by
  have deep : g.core ⊆ h.core := fun p q => (v.strict u.nest o hc cb bd q).1
  have far {q} (q' : q ∈ h.core) : q ∉ Z ∪ W := fun e => e.elim
    (Set.disjoint_left.mp h.flat.clean q'.1) (Set.disjoint_left.mp x.trim.off (x.core q'))
  rw [Set.disjoint_left]
  rintro p (q | ((q | q) | q))
  · exact far (deep q)
  · exact far (face_core _ y.sectors.split q)
  · exact fun e => e.elim (Set.disjoint_left.mp (x.strip_clean fr) (F.middle_sub q))
      (Set.disjoint_left.mp x.trim.off (x.rung.sub (F.middle_sub q)).1)
  exact far (face_core _ y.sectors.roll.roll.split q)

/-- The crosscap recorded beside the new cell. -/
theorem pattern (u : a.Cuts D) (o : Oriented a.U c h) (v : Oriented a.U b g)
    (w : Oriented a.U e l) (ok : Narrow G E T Z) (hc : 1 ≤ c) (cb : c < b) (be : b < e)
    (ed : e < d) (hk : 2 ≤ k) (more : m+2+κ < z) (sub : y.left ∪ y.ringSet ⊆ K)
    (lo : offset x.o (x.row.x (s.slot (x.l+k+1))) < l₀)
    (hi : l₀+width ≤ offset x.o (x.row.y (s.slot x.l))) :
    ∃ (N : Family n) (B : Chord n → Set V) (v : Fin n), Matching N ∧
      (Crosscap N κ ∨ Handle N κ) ∧ StrictMono (clock v ∘ pick (k := width) x.o l₀) ∧
      (∀ i p, Marked N p → clock v (pick (k := width) x.o l₀ i) < clock v p) ∧
      Ear.Routes (internal E T) (a.region l) (a.U.stop (e-1)) N B ∧
      Aside a x.trim.press (y.left ∪ y.ringSet) (pick (k := width) x.o l₀) c e N B := by
  have lm := s.lm
  have zr := s.zr
  have last := x.last
  have fit : l₀+width ≤ n := by
    have := offset_lt x.o (x.row.y (s.slot x.l))
    omega
  have up : StrictMono (clock x.o ∘ x.row.y) := x.sorted
  obtain ⟨N,B,R,-,mat,sorted,form,all,routes,aside⟩ :=
    x.arms u o w ok hc (by omega) ed (m := m+2) (κ := κ) (by omega) (by omega)
  have slot (j : Fin κ) : (⟨m+2+j,by omega⟩ : Fin x.w) = s.slot (m+2+j) :=
    Fin.ext (s.value (i := m+2+j) (by omega)).symm
  have lt {i j} (hj : j ≤ x.l+k+1) (p : i < j) : s.slot i < s.slot j := s.before p hj
  have ex (j : Fin κ) : R.x j = x.row.x (s.slot (m+2+j)) := by
    rw [(form j (by omega)).1,slot]
  have ey (j : Fin κ) : R.y j = x.row.y (s.slot (m+2+j)) := by
    rw [(form j (by omega)).2.1,slot]
  -- The first ends precede the new columns, and the second ends follow them.
  have before (j : Fin κ) (i : Fin width) :
      offset x.o (R.x j) < offset x.o (pick x.o l₀ i) := by
    rw [pick_offset fit,ex]
    have := offset_mono x.o (x.row.first (lt le_rfl (by omega : m+2+j < x.l+k+1)))
    omega
  have after (j : Fin κ) (i : Fin width) :
      offset x.o (pick x.o l₀ i) < offset x.o (R.y j) := by
    rw [pick_offset fit,ey]
    have := offset_mono x.o (up (lt (by omega) (by omega : x.l < m+2+j)))
    have := i.isLt
    omega
  have miss := aside (y.left ∪ y.ringSet) width (pick x.o l₀) sub (fun j => by
      have hj := j.isLt
      refine Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr
        ⟨y.bar_miss u o v hc cb (by omega) hk (by omega) (by omega),?_⟩,?_⟩
      · refine y.arm_miss u o v hc cb be ed.le hk (.inl ?_)
        rw [ex]
        exact ⟨offset_mono _ (x.row.first (lt (by omega) (by omega))),
          offset_mono _ (x.row.first (lt (by omega) (by omega)))⟩
      refine y.arm_miss u o v hc cb be ed.le hk (.inr ?_)
      rw [ey]
      exact ⟨offset_mono _ (up (lt (by omega) (by omega))),
        offset_mono _ (up (lt (by omega) (by omega)))⟩)
    fun i j => ⟨fun q => (before j i).ne (congrArg _ q.symm),
      fun q => (after j i).ne (congrArg _ q)⟩
  obtain ⟨v',inc,first⟩ := fresh_cut (M := Marked N) (pick_mono (o := x.o) fit) (by
    rintro p ⟨q,hq,hp⟩
    obtain ⟨j,rfl⟩ := all q hq
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact .inl fun i => (Splitting.offset_iff _ _ _).mp (before j i)
    rw [Finset.mem_singleton.mp hp]
    exact .inr fun i => (Splitting.offset_iff _ _ _).mp (after j i))
  exact ⟨N,B,v',mat,.inl ⟨x.o,R,sorted⟩,inc,first,routes,miss⟩

end Crown

#print axioms Extract.strip_clean
#print axioms Crown.added_clean
#print axioms Crown.pattern
end GNRS.Tiles
