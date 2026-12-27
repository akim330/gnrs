import Proofs.Combinatorics.GNRSOpeningAside
import Proofs.Combinatorics.GNRSChannelRingWindow

/-!
# The band of a planar strip, read from the outer gap

The bars l+1, …, l+k of a planar strip lie between bar l and bar l+k+1.
The new ring outside the strip takes its columns in the gap between the two
ends of bar l, and the new ring inside takes them between the two ends of
bar l+k+1. Cut the rim just before the first outer column. We then meet, in
this order, the outer columns, the first ends of the bars, the inner
columns, and the second ends of the bars in reverse order.

The proof reads the rim first from the second end of bar l. From there no
two of the positions in question are separated by the cut, whether or not
the outer gap contains the old cut x.o.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Column Depth Depth.Surface Round Flat Flat.Channel Flat.Channel.Fan
open Splitting Steiner Bend Strip Function

namespace Recut
variable {n l w : ℕ} {o q p r : Fin n}

/-- Moving the cut to a later position q keeps the order before q. -/
theorem clock_before (pr : clock o p < clock o r) (rq : clock o r < clock o q) :
    clock q p < clock q r := by
  unfold clock at *
  split_ifs at * <;> omega

/-- The columns of a window are met in their order. -/
theorem window_mono (room : l+w ≤ n) : StrictMono (clock o ∘ (pick o l : Fin w → Fin n)) := by
  intro i j ij
  apply (offset_iff ..).mp
  rw [pick_offset room,pick_offset room]
  exact Nat.add_lt_add_left ij l

/-- A window which starts behind q and ends before r lies between them. -/
theorem window_between (lo : offset o q < l) (hi : l+w ≤ offset o r) (j : Fin w) :
    clock o q < clock o (pick o l j) ∧ clock o (pick o l j) < clock o r := by
  have room : l+w ≤ n := hi.trans (offset_lt ..).le
  constructor <;> apply (offset_iff ..).mp <;> rw [pick_offset room] <;> omega

end Recut
open Recut

universe u
variable {V : Type u} [Fintype V] {G E : SimpleGraph V} {M : List V} {T Z W K : Set V}
  {n d c k room m z δ : ℕ} {a : Active E T Z M n d} {D : Column.Rotation a.P}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}

/-- The bars l+1, …, l+k read from a cut v₀ in the outer gap, just before
the columns of the outer ring. -/
theorem Extract.recut (x : Extract a h W K true k room)
    (s : Fan.Selection x.w x.l m z (x.l+k+1) δ) {l₀ l₁ w₀ w₁ : ℕ} (h₀ : 0 < w₀)
    (lo₁ : offset x.o (x.row.x (s.slot (x.l+k+1))) < l₁)
    (hi₁ : l₁+w₁ ≤ offset x.o (x.row.y (s.slot (x.l+k+1))))
    (lo₀ : offset (x.row.y (s.slot (m+1))) (x.row.y (s.slot x.l)) < l₀)
    (hi₀ : l₀+w₀ ≤ offset (x.row.y (s.slot (m+1))) (x.row.x (s.slot x.l))) :
    ∃ (v₀ : Fin n) (band : Bend.Row x.N v₀ k),
      (∀ t : Fin k, band.x t = x.row.x ⟨x.l+1+t,by have := x.last; omega⟩) ∧
      (∀ t : Fin k, band.y t = x.row.y ⟨x.l+1+t,by have := x.last; omega⟩) ∧
      band.Down ∧
      StrictMono (clock v₀ ∘ (pick (x.row.y (s.slot (m+1))) l₀ : Fin w₀ → Fin n)) ∧
      StrictMono (clock v₀ ∘ (pick x.o l₁ : Fin w₁ → Fin n)) ∧
      (∀ (j : Fin w₀) t, clock v₀ (pick (x.row.y (s.slot (m+1))) l₀ j) < clock v₀ (band.x t)) ∧
      (∀ (j : Fin w₁) t, clock v₀ (band.x t) < clock v₀ (pick x.o l₁ j)) ∧
      ∀ (j : Fin w₁) t, clock v₀ (pick x.o l₁ j) < clock v₀ (band.y t) := by
  have last := x.last
  have anti : StrictAnti (clock x.o ∘ x.row.y) := x.sorted
  let e (t : Fin k) : Fin x.w := ⟨x.l+1+t,by omega⟩
  have inc : StrictMono e := fun i j ij => Fin.mk_lt_mk.mpr (Nat.add_lt_add_left ij _)
  -- The bars of the band come after bar l and before bar l+k+1.
  have low (t : Fin k) : s.slot x.l < e t := by
    apply Fin.lt_def.mpr
    rw [s.value (by omega)]
    change x.l < x.l+1+t
    omega
  have high (t : Fin k) : e t < s.slot (x.l+k+1) := by
    apply Fin.lt_def.mpr
    rw [s.value le_rfl]
    change x.l+1+t < x.l+k+1
    omega
  -- First read everything from the second end q of bar l.
  set p := x.row.y (s.slot (m+1))
  set q := x.row.y (s.slot x.l)
  let f : Fin w₀ → Fin n := pick p l₀
  let g : Fin w₁ → Fin n := pick x.o l₁
  have fm : StrictMono (clock p ∘ f) := window_mono (hi₀.trans (offset_lt ..).le)
  have gm : StrictMono (clock x.o ∘ g) := window_mono (hi₁.trans (offset_lt ..).le)
  have fb (j) := window_between lo₀ hi₀ j
  have gb (j) := window_between lo₁ hi₁ j
  have yq (t : Fin k) : clock x.o (x.row.y (e t)) < clock x.o q := anti (low t)
  have gy (j t) : clock x.o (g j) < clock x.o (x.row.y (e t)) :=
    (gb j).2.trans (anti (high t))
  have xg (t j) : clock x.o (x.row.x (e t)) < clock x.o (g j) :=
    (x.row.first (high t)).trans (gb j).1
  have fm' : StrictMono (clock q ∘ f) := fun i j ij => clock_rotate (fb i).1.le (fm ij)
  have fx (j) : clock q (f j) < clock q (x.row.x (s.slot x.l)) :=
    clock_rotate (fb j).1.le (fb j).2
  have xx (t) : clock q (x.row.x (s.slot x.l)) < clock q (x.row.x (e t)) :=
    clock_before (x.row.first (low t)) (x.row.apart ..)
  -- From q, the first outer column precedes all positions below.
  let v := f ⟨0,h₀⟩
  have vf (j) : clock q v ≤ clock q (f j) := fm'.monotone (Nat.zero_le j.val)
  have vx (t) : clock q v ≤ clock q (x.row.x (e t)) := ((fx _).trans (xx t)).le
  have xg' (t j) : clock q (x.row.x (e t)) < clock q (g j) :=
    clock_before (xg t j) ((gb j).2.trans ((anti (high t)).trans (yq t)))
  have xy' (i j) : clock q (x.row.x (e i)) < clock q (x.row.y (e j)) :=
    clock_before (x.row.apart ..) (yq j)
  let band : Bend.Row x.N v k :=
    { x := fun t => x.row.x (e t)
      y := fun t => x.row.y (e t)
      chord := fun t => x.row.chord (e t)
      first := fun i j ij => clock_rotate (vx i)
        (clock_before (x.row.first (inc ij)) (x.row.apart ..))
      apart := fun i j => clock_rotate (vx i) (xy' i j) }
  refine ⟨v,band,fun _ => rfl,fun _ => rfl,?_,fun i j ij => clock_rotate (vf i) (fm' ij),?_,
    fun j t => clock_rotate (vf j) ((fx j).trans (xx t)),
    fun j t => clock_rotate (vx t) (xg' t j),?_⟩
  · intro i j ij
    exact clock_rotate ((vx i).trans (xy' i j).le) (clock_before (anti (inc ij)) (yq i))
  · -- This also holds for an empty band, so compare with bar l itself.
    intro i j ij
    have xl : s.slot x.l < s.slot (x.l+k+1) := s.before (by omega) le_rfl
    have gq (j) : clock x.o (g j) < clock x.o q := (gb j).2.trans (anti xl)
    have one := clock_before ((x.row.first xl).trans (gb i).1) (gq i)
    exact clock_rotate ((fx _).trans one).le (clock_before (gm ij) (gq j))
  intro j t
  exact clock_rotate ((vx t).trans (xg' t j).le) (clock_before (gy j t) (yq t))

#print axioms Extract.recut
#print axioms clock_before
#print axioms window_mono
#print axioms window_between
end GNRS.Tiles
