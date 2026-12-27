import Proofs.Combinatorics.GNRSJoiningSecond
import Proofs.Combinatorics.GNRSGluingMarks

/-!
# The direction of a strip on its two wheels

The outer side of the second strip is known as an arc of a wheel only up
to reversal. Three pins decide the direction. On the first wheel the pins
are met in increasing order, so the side is read forwards. On the second
wheel it is read forwards if the strip is compatible with the two
channels, and backwards if it is reversed.
-/

noncomputable section
namespace GNRS.Flat
open SimpleGraph Disc Set Strip Function List Column Channel Tiles

section Wheel
variable {V : Type*} {G : SimpleGraph V} {n : ℕ} {M : List V} {p q r : V} {i j k : Fin n}

/-- Three marks in columns with increasing indices fix the direction. -/
theorem Wheel.forward_of_marks (W : Wheel G n) (ij : i < j) (jk : j < k)
    (hp : p ∈ W.block i) (hq : q ∈ W.block j) (hr : r ∈ W.block k)
    (s : Depth.Surface.Same W.rim M) (y : [p,q,r] <+ M) : W.rim ~r M := by
  let o : Fin n := ⟨0,i.pos⟩
  have up {x y : Fin n} (h : x < y) : offset o x < offset o y :=
    offset_mono o (by rw [clock_zero rfl,clock_zero rfl]; exact h)
  exact same_forward W.neat s (W.rotation o) (marks_three W o (up ij) (up jk) hp hq hr) y

theorem Wheel.backward_of_marks (W : Wheel G n) (ij : i < j) (jk : j < k)
    (hp : p ∈ W.block i) (hq : q ∈ W.block j) (hr : r ∈ W.block k)
    (s : Depth.Surface.Same W.rim M) (y : [r,q,p] <+ M) : W.rim ~r M.reverse := by
  refine W.forward_of_marks ij jk hp hq hr ?_ (by simpa using y.reverse)
  rcases s with s | s
  · exact .inr s.reverse
  exact .inl (by simpa using s.reverse)
end Wheel

variable {V : Type*} [Fintype V] {G P P' : SimpleGraph V}
  {Z K R J S : Set V} {D₀ : Column.Rotation P} {D₁ : Column.Rotation P'}
  {n d a c n' d' a' c' k q w₀ i : ℕ} {U : Channel P n d} {T : Channel P' n' d'}

namespace ThreeCuts.Second
variable {b : ThreeCuts G Z K R D₀ U a c q} {b' : ThreeCuts G Z J S D₁ T a' c' q}
  (σ : b.Second b' k w₀) {L : List V}

theorem mem_upper (hi : i < σ.w) :
    σ.pin true i ∈ (U.wheel (a+c)).block (σ.f ⟨i,hi⟩) := by
  have := b.pos
  have := b.depth
  rw [σ.upper.eq ⟨i,hi⟩]
  exact U.stop_block (by omega) (by omega) _

theorem mem_lower (hi : i < σ.w) :
    σ.pin false i ∈ (T.wheel (a'+c')).block (σ.g ⟨i,hi⟩) := by
  have := b'.pos
  have := b'.depth
  rw [σ.lower.eq ⟨i,hi⟩]
  exact T.stop_block (by omega) (by omega) _

theorem marks_upper (pos : 0 < k) :
    [σ.pin true σ.l,σ.pin true (σ.l+1),σ.pin true (σ.l+k+1)] <+
      Depth.Strip.two σ.box.a σ.box.U σ.box.b L := by
  have m : σ.pin true (σ.l+1) ∈ σ.box.U := σ.ladder.high _ (by omega) (by omega)
  rw [← σ.atA,← σ.atB]
  exact ((singleton_sublist.mpr m).append ((nil_sublist L).cons_cons σ.box.b)).cons_cons σ.box.a

theorem marks_lower (pos : 0 < k) :
    [σ.pin false (σ.l+k+1),σ.pin false (σ.l+1),σ.pin false σ.l] <+
      Depth.Strip.two σ.box.c σ.box.O σ.box.r L := by
  have m : σ.pin false (σ.l+1) ∈ σ.box.O := σ.ladder.low _ (by omega) (by omega)
  rw [← σ.atC,← σ.atR]
  exact ((singleton_sublist.mpr m).append ((nil_sublist L).cons_cons σ.box.r)).cons_cons σ.box.c

/-- The first side of the strip is read forwards. -/
theorem turn_upper (pos : 0 < k) (s : Depth.Surface.Same (U.wheel (a+c)).rim
    (Depth.Strip.two σ.box.a σ.box.U σ.box.b L)) :
    (U.wheel (a+c)).rim ~r Depth.Strip.two σ.box.a σ.box.U σ.box.b L := by
  have := σ.last
  exact (U.wheel (a+c)).forward_of_marks
    (σ.inc (Fin.mk_lt_mk.mpr (show σ.l < σ.l+1 by omega)))
    (σ.inc (Fin.mk_lt_mk.mpr (show σ.l+1 < σ.l+k+1 by omega)))
    (σ.mem_upper (by omega)) (σ.mem_upper (by omega)) (σ.mem_upper (by omega)) s
    (σ.marks_upper pos)

/-- The second side of a compatible strip is read forwards. -/
theorem turn_lower (pos : 0 < k) (rev : σ.rev = true)
    (s : Depth.Surface.Same (T.wheel (a'+c')).rim
      (Depth.Strip.two σ.box.c σ.box.O σ.box.r L)) :
    (T.wheel (a'+c')).rim ~r Depth.Strip.two σ.box.c σ.box.O σ.box.r L := by
  have := σ.last
  have dec : StrictAnti σ.g := by simpa [rev] using σ.sorted
  exact (T.wheel (a'+c')).forward_of_marks
    (dec (Fin.mk_lt_mk.mpr (show σ.l+1 < σ.l+k+1 by omega)))
    (dec (Fin.mk_lt_mk.mpr (show σ.l < σ.l+1 by omega)))
    (σ.mem_lower (by omega)) (σ.mem_lower (by omega)) (σ.mem_lower (by omega)) s
    (σ.marks_lower pos)

/-- The second side of a reversed strip is read backwards. -/
theorem turn_lower' (pos : 0 < k) (rev : σ.rev = false)
    (s : Depth.Surface.Same (T.wheel (a'+c')).rim
      (Depth.Strip.two σ.box.c σ.box.O σ.box.r L)) :
    (T.wheel (a'+c')).rim ~r (Depth.Strip.two σ.box.c σ.box.O σ.box.r L).reverse := by
  have := σ.last
  have inc : StrictMono σ.g := by simpa [rev] using σ.sorted
  exact (T.wheel (a'+c')).backward_of_marks
    (inc (Fin.mk_lt_mk.mpr (show σ.l < σ.l+1 by omega)))
    (inc (Fin.mk_lt_mk.mpr (show σ.l+1 < σ.l+k+1 by omega)))
    (σ.mem_lower (by omega)) (σ.mem_lower (by omega)) (σ.mem_lower (by omega)) s
    (σ.marks_lower pos)

#print axioms Wheel.forward_of_marks
#print axioms Wheel.backward_of_marks
#print axioms mem_upper
#print axioms mem_lower
#print axioms marks_upper
#print axioms marks_lower
#print axioms turn_upper
#print axioms turn_lower
#print axioms turn_lower'
end ThreeCuts.Second
end GNRS.Flat
