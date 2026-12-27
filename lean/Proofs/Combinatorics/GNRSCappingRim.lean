module

public import Proofs.Combinatorics.GNRSGluingNarrow
public import Proofs.Combinatorics.GNRSGluingQuarters
public import Proofs.Combinatorics.GNRSOpeningTrace
public import Proofs.Combinatorics.GNRSOpeningChord
public import Proofs.Combinatorics.GNRSChannelRingPins

/-!
# The rim of a crosscap strip

The two sides of a crosscap strip are met in the same direction on the
rim. Between two of its bars we cut the annulus at four radial paths,
one column away from the bars. The four sectors, the strip and its two
gaps then give a single list of the rim.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Column Depth Depth.Surface Round Flat Flat.Channel Steiner Bend Strip

universe u
variable {V : Type u} [Fintype V] {E : SimpleGraph V} {M : List V} {T Z W K : Set V}
  {n d c k room m z δ : ℕ} {a : Active E T Z M n d} {D : Column.Rotation a.P}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}

namespace Extract
variable (x : Extract a h W K false k room)

abbrev twist : List V := Depth.Strip.four x.rung.box.a x.rung.box.U x.rung.box.b x.A
  x.rung.box.r x.rung.box.O.reverse x.rung.box.c x.A'

theorem up : x.row.Up := x.sorted

/-- The direction of the rim is the direction of the upper side. -/
theorem straight (hc : 1 ≤ c) (cd : c < d) (hk : 2 ≤ k) :
    (a.U.wheel c).rim ~r x.twist := by
  have last := x.last
  have pin (j) (hj : j < x.w) : x.pin true j = a.U.stop (c-1) (x.row.x ⟨j,hj⟩) :=
    x.upper.eq ⟨j,hj⟩
  have lt (i j) (hi : i < x.w) (hj : j < x.w) (ij : i < j) :
      offset x.o (x.row.x ⟨i,hi⟩) < offset x.o (x.row.x ⟨j,hj⟩) :=
    offset_mono _ (x.row.first (Fin.mk_lt_mk.mpr ij))
  have rim := (a.U.wheel c).rotation x.o
  have mk := marks_three (a.U.wheel c) x.o (lt x.l (x.l+1) (by omega) (by omega) (by omega))
    (lt (x.l+1) (x.l+2) (by omega) (by omega) (by omega)) (gate_block hc cd _)
    (gate_block hc cd _) (gate_block hc cd _)
  rw [← pin,← pin,← pin] at mk
  have asc := x.rung.ladder.asc (x.l+1) (x.l+2) (by omega) (by omega) (by omega)
  have o : Same (a.U.wheel c).rim x.twist := by
    have := x.order
    simpa using this
  refine same_forward (rim.nodup_iff.mpr (List.Pairwise.imp (fun h => h)
    ((a.U.wheel c).run_neat x.o (Nat.zero_le _) le_rfl))) o rim mk ?_
  have e : x.twist = x.rung.box.a :: (x.rung.box.U ++ x.rung.box.b :: (x.A ++
      x.rung.box.r :: (x.rung.box.O.reverse ++ x.rung.box.c :: x.A'))) := rfl
  rw [e,x.rung.a]
  exact (asc.trans (sublist_append_left _ _)).cons_cons _

end Extract

/-- All parts of the rim at once. The four starts of columns are the
ends of the radial paths. -/
theorem Extract.cap_rim (x : Extract a h W K false k room) (hc : 1 ≤ c) (cd : c < d)
    (hk : 2 ≤ k) (s : Fan.Selection x.w x.l m z (x.l+k+1) δ)
    (F : Division (pressed h.rest (T ∩ h.society) W (K ∩ h.society)) x.rung.T
      (x.rung.box.box x.rung.X x.rung.Y) x.l (x.l+k+1) m z x.pin x.bar) {A B C B' : List V}
    (outer : (a.U.wheel c).rim ~r Depth.Strip.four
      (a.U.start c (x.row.x (s.slot (m+1)))) A (a.U.start c (x.row.x (s.slot (z-1)))) B
      (a.U.start c (x.row.y (s.slot (m+1)))) C (a.U.start c (x.row.y (s.slot (z-1)))) B') :
    ∃ B₀ B₁ D₀ D₁,
      F.U₁ = D₁ ++ a.U.start c (x.row.x (s.slot (m+1))) ::
        (A ++ a.U.start c (x.row.x (s.slot (z-1))) :: B₀) ∧
      F.O₁.reverse = B₁ ++ a.U.start c (x.row.y (s.slot (m+1))) ::
        (C ++ a.U.start c (x.row.y (s.slot (z-1))) :: D₀) ∧
      B = B₀ ++ x.pin true z :: (F.U₂ ++ x.rung.box.b :: (x.A ++ x.rung.box.r ::
        (F.O₀.reverse ++ x.pin false m :: B₁))) ∧
      B' = D₀ ++ x.pin false z :: (F.O₂.reverse ++ x.rung.box.c :: (x.A' ++ x.rung.box.a ::
        (F.U₀ ++ x.pin true m :: D₁))) := by
  have rim := (a.U.wheel c).rotation x.o
  have nd := rim.nodup_iff.mpr ((a.U.wheel c).run_neat x.o (Nat.zero_le _) le_rfl)
  have lm := s.lm
  have mz := s.middle
  have zr := s.zr
  have ltx {i j} (ij : i < j) (jr : j ≤ x.l+k+1) :
      offset x.o (x.row.x (s.slot i)) < offset x.o (x.row.x (s.slot j)) :=
    offset_mono _ (x.row.first (s.before ij jr))
  have lty {i j} (ij : i < j) (jr : j ≤ x.l+k+1) :
      offset x.o (x.row.y (s.slot i)) < offset x.o (x.row.y (s.slot j)) :=
    offset_mono _ (x.up (s.before ij jr))
  have top := marks (a.U.wheel c) x.o
    [(x.row.x (s.slot m),x.pin true m),(x.row.x (s.slot (m+1)),a.U.start c _),
      (x.row.x (s.slot (z-1)),a.U.start c _),(x.row.x (s.slot z),x.pin true z)]
    (by
      have p := ltx (i := m) (j := m+1) (by omega) (by omega)
      have q := ltx (i := m+1) (j := z-1) (by omega) (by omega)
      have r := ltx (i := z-1) (j := z) (by omega) (by omega)
      simp only [List.pairwise_cons,mem_cons,not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
      refine ⟨⟨p,p.trans q,(p.trans q).trans r⟩,⟨q,q.trans r⟩,r,?_⟩
      simp)
    (by
      simp only [mem_cons,not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
      refine ⟨?_,a.U.first c cd _,a.U.first c cd _,?_⟩
      · rw [s.pin_at x.upper (by omega)]; exact gate_block hc cd _
      rw [s.pin_at x.upper (by omega)]; exact gate_block hc cd _)
  have bot := marks (a.U.wheel c) x.o
    [(x.row.y (s.slot m),x.pin false m),(x.row.y (s.slot (m+1)),a.U.start c _),
      (x.row.y (s.slot (z-1)),a.U.start c _),(x.row.y (s.slot z),x.pin false z)]
    (by
      have p := lty (i := m) (j := m+1) (by omega) (by omega)
      have q := lty (i := m+1) (j := z-1) (by omega) (by omega)
      have r := lty (i := z-1) (j := z) (by omega) (by omega)
      simp only [List.pairwise_cons,mem_cons,not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
      refine ⟨⟨p,p.trans q,(p.trans q).trans r⟩,⟨q,q.trans r⟩,r,?_⟩
      simp)
    (by
      simp only [mem_cons,not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
      refine ⟨?_,a.U.first c cd _,a.U.first c cd _,?_⟩
      · rw [s.pin_at x.lower (by omega)]; exact gate_block hc cd _
      rw [s.pin_at x.lower (by omega)]; exact gate_block hc cd _)
  have low : x.rung.box.O.reverse = F.O₀.reverse ++ x.pin false m ::
      (F.O₁.reverse ++ x.pin false z :: F.O₂.reverse) := by
    have := congrArg List.reverse F.lower
    simpa [Corners.box] using this
  exact quarters nd rim (x.straight hc cd hk) F.upper low (by simpa using top)
    (by simpa using bot) outer
end GNRS.Tiles
