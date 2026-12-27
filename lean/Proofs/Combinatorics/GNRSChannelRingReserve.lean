import Proofs.Combinatorics.GNRSBendES

/-!
# Reserving a prescribed window at either end of a row

Discard t positions at each end before choosing the quiet strip.
The remaining positions keep their full relative order. Every
choice of two facing pins then has at least t old columns in
each of the two gaps, even when the quiet strip is the first
or the last available one.
-/

namespace GNRS.Bend

variable {n N w i j t : ℕ} {o : Fin n} {M : Family n}

/-- A strictly increasing map on a finite ordinal gains at least
one step per index. This is the finite-interval analogue of
Mathlib's `StrictMono.add_le_nat`. -/
theorem fin_steps {f : Fin N → ℕ} (inc : StrictMono f) (a b : Fin N)
    (span : a.val+t ≤ b.val) : f a+t ≤ f b := by
  induction t generalizing b with
  | zero => exact inc.monotone (show a ≤ b from span)
  | succ t ih =>
    let c : Fin N := ⟨a.val+t,by omega⟩
    exact (Nat.add_le_add_right (ih c le_rfl) 1).trans (inc (show c < b from span))

theorem fin_steps_anti {f : Fin N → ℕ} (dec : StrictAnti f) (a b : Fin N)
    (span : a.val+t ≤ b.val) : f b+t ≤ f a := by
  induction t generalizing b with
  | zero => exact dec.antitone (show a ≤ b from span)
  | succ t ih =>
    let c : Fin N := ⟨a.val+t,by omega⟩
    have lt := dec (show c < b from span)
    have := ih c le_rfl
    omega

theorem clock_range (o u v : Fin n) : clock o u < clock o v + n := by
  unfold clock
  split_ifs <;> omega

/-- Keep w successive positions after the first t. -/
def middle (enough : w+2*t ≤ N) (i : Fin w) : Fin N := ⟨i.val+t,by omega⟩

theorem middle_mono (enough : w+2*t ≤ N) : StrictMono (middle enough) :=
  fun _ _ m => Fin.mk_lt_mk.mpr (Nat.add_lt_add_right m _)

/-- On a single bank, every retained site leaves t positions
before it in the original linear order. -/
theorem middle_inc {f : Fin N → Fin n} (enough : w+2*t ≤ N)
    (inc : StrictMono (clock o ∘ f)) (i : Fin w) :
    ∃ j, clock o (f j)+t ≤ clock o (f (middle enough i)) :=
  ⟨⟨i.val,by omega⟩,fin_steps inc _ _ le_rfl⟩

theorem middle_dec {f : Fin N → Fin n} (enough : w+2*t ≤ N)
    (dec : StrictAnti (clock o ∘ f)) (i : Fin w) :
    ∃ j, clock o (f j)+t ≤ clock o (f (middle enough i)) :=
  ⟨⟨i.val+t+t,by omega⟩,fin_steps_anti dec _ _ le_rfl⟩

/-- Enough unselected positions in both open intervals between
any first-bank and second-bank pins. -/
structure Row.Room (A : Row M o w) (t : ℕ) : Prop where
  inner : ∀ i j, clock o (A.x i)+t < clock o (A.y j)
  outer : ∀ i j, clock o (A.y j)+t < clock o (A.x i)+n

namespace Row

variable (A : Row M o N) (enough : w+2*t ≤ N)

def reserve : Row M o w := A.select (Bend.middle enough) (middle_mono enough)

theorem reserve_up (h : A.Up) : (A.reserve enough).Up :=
  (show StrictMono (clock o ∘ A.y) from h).comp (middle_mono enough)

theorem reserve_down (h : A.Down) : (A.reserve enough).Down :=
  (show StrictAnti (clock o ∘ A.y) from h).comp_strictMono (middle_mono enough)

theorem reserve_room : (A.reserve enough).Room t := by
  constructor
  · intro i j
    let k : Fin N := ⟨i.val+t+t,by omega⟩
    have p : clock o (A.x (Bend.middle enough i))+t ≤ clock o (A.x k) :=
      fin_steps A.first _ _ le_rfl
    exact p.trans_lt (A.apart _ _)
  intro i j
  obtain ⟨k,m⟩ := middle_inc enough A.first i
  change clock o (A.y (Bend.middle enough j))+t < clock o (A.x (Bend.middle enough i))+n
  have := clock_range o (A.y (Bend.middle enough j)) (A.x k)
  omega

#print axioms reserve
#print axioms reserve_up
#print axioms reserve_down
#print axioms reserve_room
end Row

#print axioms fin_steps
#print axioms fin_steps_anti
#print axioms clock_range
#print axioms middle
#print axioms middle_mono
#print axioms middle_inc
#print axioms middle_dec
end GNRS.Bend
