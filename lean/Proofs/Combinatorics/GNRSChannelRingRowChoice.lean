import Proofs.Combinatorics.GNRSChannelRingRecut

/-!
# The two sector layouts of an actual ordered row

In the order-preserving case the early and late banks are
paired across the two gaps. In the reversed case the late
banks form one gap and the early banks form the other. The
four spare cut positions are distinct in both cases.
-/

namespace GNRS.Flat.Channel.Fan
open SimpleGraph Bend Set

variable {V : Type*} {G : SimpleGraph V} {n D a d w l m z r : ℕ}
  {U : Channel G n D} {o : Fin n} {M : Family n}
  {X Y L R : Bank n} {f : Fin w → Fin n}

/-- The two marked bank intervals specify all arguments of
a sector layout, including both spare columns. -/
abbrev Banks (U : Channel G n D) (o : Fin n) (a d : ℕ) (X Y : Bank n) :=
  Layout U o a d X.rail Y.rail X.spare X.outer X.inner Y.inner Y.outer Y.spare

theorem between_banks (U : Channel G n D) (pa : 1 ≤ a) (room : a+d ≤ D)
    (left : LeftOrder o d X) (right : RightOrder o d Y)
    (gap : clock o X.inner < clock o Y.inner) :
    Banks U o a d X Y :=
  ⟨⟨pa,room,offset_mono _ (left.inner.trans (gap.trans right.inner)),
    fun i j ij jd => offset_mono _ (left.rail i j ij jd),
    fun i j ij jd => offset_mono _ (right.rail i j ij jd)⟩,
    offset_mono _ left.spare,offset_mono _ left.outer,offset_mono _ left.inner,
    offset_mono _ gap,offset_mono _ right.inner,offset_mono _ right.outer,offset_mono _ right.spare⟩

theorem across_origin (U : Channel G n D) (pa : 1 ≤ a) (room : a+d ≤ D)
    (left : LeftOrder o d L) (right : RightOrder o d R)
    (gap : clock o R.spare < clock o L.spare) :
    Banks U L.spare a d L R :=
  between_banks U pa room left.recut (right.recut gap)
    (shift_across left.bound.le (right.bound.trans gap))

/-- The first sector is read in the original order starting at o,
the second in the cyclic order starting at its own left spare. -/
structure Opposite (U : Channel G n D) (o : Fin n) (a d : ℕ) (X Y L R : Bank n) : Prop where
  first : Banks U o a d X Y
  second : Banks U L.spare a d L R
  before : clock o R.spare < clock o X.spare
  after : clock o Y.spare < clock o L.spare

theorem Opposite.order (h : Opposite U o a d X Y L R) :
    clock o R.spare < clock o X.spare ∧ clock o X.spare < clock o Y.spare ∧
      clock o Y.spare < clock o L.spare :=
  ⟨h.before,lt_of_not_ge fun e => h.first.ij.not_ge (by unfold offset; omega),h.after⟩

theorem Opposite.dis (h : Opposite U o a d X Y L R) :
    Disjoint (closed o X.spare Y.spare) (closed L.spare L.spare R.spare) :=
  spare_disjoint h.before h.after

namespace Selection

variable (s : Selection w l m z r d) (U : Channel G n D)
  (pa : 1 ≤ a) (room : a+d ≤ D)

include s pa room

theorem increasing (A : Row M o w) (inc : A.Up) :
    Opposite U o a d (s.late A.x) (s.early A.y) (s.late A.y) (s.early A.x) :=
  ⟨between_banks U pa room (s.late_increasing A.first) (s.early_increasing inc)
      (A.apart _ _),
    across_origin U pa room (s.late_increasing inc) (s.early_increasing A.first)
      (A.apart _ _),A.first s.spares,inc s.spares⟩

theorem decreasing (A : Row M o w) (dec : A.Down) :
    Opposite U o a d (s.late A.x) (s.late A.y) (s.early A.y) (s.early A.x) :=
  ⟨between_banks U pa room (s.late_increasing A.first) (s.late_decreasing dec)
      (A.apart _ _),
    across_origin U pa room (s.early_decreasing dec) (s.early_increasing A.first)
      (A.apart _ _),A.first s.spares,dec s.spares⟩

/-- For a row joining different old wheels each wheel has only
one sector. The unselected middle interval lies outside it. -/
theorem single_inc (inc : StrictMono (clock o ∘ f)) :
    Banks U (s.late f).spare a d (s.late f) (s.early f) :=
  across_origin U pa room (s.late_increasing inc) (s.early_increasing inc) (inc s.spares)

theorem single_dec (dec : StrictAnti (clock o ∘ f)) :
    Banks U (s.early f).spare a d (s.early f) (s.late f) :=
  across_origin U pa room (s.early_decreasing dec) (s.late_decreasing dec) (dec s.spares)

#print axioms increasing
#print axioms decreasing
#print axioms single_inc
#print axioms single_dec
end Selection

#print axioms between_banks
#print axioms across_origin
#print axioms Opposite.order
#print axioms Opposite.dis
end GNRS.Flat.Channel.Fan
