import Proofs.Combinatorics.GNRSChannelRingRowChoice
import Proofs.Combinatorics.GNRSChannelRingReserve

/-!
# Window bounds on the two selected sectors

Reserve positions once before selecting a clean subinterval.
These bounds apply uniformly to every subsequent choice of the
four indices and to either orientation of the second bank.
-/

namespace GNRS.Flat.Channel.Fan
open Bend

variable {n w N l m z r d width : ℕ} {o : Fin n} {M : Family n}
  {X Y : Bank n} {f : Fin w → Fin n}

/-- Begin the radial window immediately after the left inner
corner. Its last column is strictly before the other corner. -/
def Space (o : Fin n) (X Y : Bank n) (width : ℕ) :=
  offset o X.inner + 1 + width ≤ offset o Y.inner

theorem space_of_order (h : clock o X.inner + width < clock o Y.inner) :
    Space o X Y width := by
  unfold Space offset
  unfold clock at *
  split_ifs at * <;> omega

theorem space_of_wrap (left : LeftOrder o d X) (right : RightOrder o d Y)
    (order : clock o Y.spare < clock o X.spare)
    (h : clock o X.inner + width < clock o Y.inner + n) :
    Space X.spare X Y width := by
  have := advance left.bound.le
  have := wrap (right.bound.trans order)
  unfold Space
  omega

namespace Selection

variable (s : Selection w l m z r d) {A : Row M o w}

theorem increasing_space (inc : A.Up) (wide : A.Room width) :
    Space o (s.late A.x) (s.early A.y) width ∧
    Space (s.late A.y).spare (s.late A.y) (s.early A.x) width :=
  ⟨space_of_order (wide.inner _ _),
    space_of_wrap (s.late_increasing inc) (s.early_increasing A.first) (A.apart _ _)
      (wide.outer _ _)⟩

theorem decreasing_space (dec : A.Down) (wide : A.Room width) :
    Space o (s.late A.x) (s.late A.y) width ∧
    Space (s.early A.y).spare (s.early A.y) (s.early A.x) width :=
  ⟨space_of_order (wide.inner _ _),
    space_of_wrap (s.early_decreasing dec) (s.early_increasing A.first) (A.apart _ _)
      (wide.outer _ _)⟩

/-- A single ordered bank in its own channel. -/
theorem single_inc_space {g : Fin N → Fin n} (room : w+2*width ≤ N)
    (inc : StrictMono (clock o ∘ g)) :
    let f := g ∘ Bend.middle room
    Space (s.late f).spare (s.late f) (s.early f) width := by
  let f := g ∘ Bend.middle room
  have p : StrictMono (clock o ∘ f) := inc.comp (middle_mono room)
  apply space_of_wrap (s.late_increasing p) (s.early_increasing p) (p s.spares)
  obtain ⟨i,h⟩ := middle_inc room inc (s.slot l)
  change clock o (f (s.slot r)) + width < clock o (g (Bend.middle room (s.slot l))) + n
  have := clock_range o (f (s.slot r)) (g i)
  omega

theorem single_dec_space {g : Fin N → Fin n} (room : w+2*width ≤ N)
    (dec : StrictAnti (clock o ∘ g)) :
    let f := g ∘ Bend.middle room
    Space (s.early f).spare (s.early f) (s.late f) width := by
  let f := g ∘ Bend.middle room
  have p : StrictAnti (clock o ∘ f) := dec.comp_strictMono (middle_mono room)
  apply space_of_wrap (s.early_decreasing p) (s.late_decreasing p) (p s.spares)
  obtain ⟨i,h⟩ := middle_dec room dec (s.slot r)
  change clock o (f (s.slot l)) + width < clock o (g (Bend.middle room (s.slot r))) + n
  have := clock_range o (f (s.slot l)) (g i)
  omega

#print axioms increasing_space
#print axioms decreasing_space
#print axioms single_inc_space
#print axioms single_dec_space
end Selection

#print axioms space_of_order
#print axioms space_of_wrap
end GNRS.Flat.Channel.Fan
