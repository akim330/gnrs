import Proofs.Combinatorics.GNRSChordTarget

/-!
# Counting rungs that separate two sites

The transaction order places each site inside an initial segment of
the rungs. Its length is the rank of the site. This remains true on
the reversed bank because the order of the rungs there is reversed
in the transaction order as well. Thus the separation distance counts
the difference of two nested initial segments.
-/

noncomputable section
namespace GNRS.Chord.Rungs
open Bend Finset
open scoped Classical

variable {n w : ℕ} {M : Family n} {o z : Fin n} {f : Bool}
  (R : Rungs M o f w)

/-- Number of base rungs having the site in their open segment. -/
def rank (z : Fin n) : ℕ := (univ.filter (R.inside z)).card

theorem rank_le (z : Fin n) : R.rank z ≤ w := by
  simpa [rank] using (card_le_univ (univ.filter (R.inside z)))

private lemma clock_bound (o z : Fin n) : clock o z < 2*n := by
  unfold clock
  split <;> omega

/-- On the first bank, membership in a rung segment is decided solely
by comparison to its first end. -/
lemma inside_left (hz : clock o z < clock o R.cut) (i : Fin w) :
    R.inside z i ↔ clock o (R.x i) < clock o z := by
  unfold inside position
  rw [ite_eq_left (R.left i), ite_eq_left hz, ite_eq_right (R.right i).not_gt]
  exact and_iff_left ((clock_bound o z).trans_le (Nat.le_add_right _ _))

/-- Reversing the order reverses the coordinate comparison. -/
lemma flip_lt (o a b : Fin n) (f : Bool) :
    coord o (!f) a < coord o (!f) b ↔ coord o f b < coord o f a := by
  cases f
  · exact coord_false_lt.symm
  · exact coord_false_lt

/-- On the second bank the relevant comparison is in the oriented
rung coordinates, valid for both choices of twist. -/
lemma inside_right (hz : clock o R.cut ≤ clock o z) (i : Fin w) :
    R.inside z i ↔ coord o f (R.y i) < coord o f z := by
  unfold inside position
  rw [ite_eq_left (R.left i), ite_eq_right hz.not_gt, ite_eq_right (R.right i).not_gt,
    and_iff_right ((clock_bound o (R.x i)).trans_le (Nat.le_add_right _ _)),
    Nat.add_lt_add_iff_left, flip_lt]

/-- The rungs containing a site form an initial segment. -/
private lemma earlier {i j : Fin w} (h : i ≤ j) (hj : R.inside z j) :
    R.inside z i := by
  rcases lt_or_ge (clock o z) (clock o R.cut) with hz | hz
  · exact (R.inside_left hz i).mpr
      ((R.first.monotone h).trans_lt ((R.inside_left hz j).mp hj))
  · exact (R.inside_right hz i).mpr
      ((R.second.monotone h).trans_lt ((R.inside_right hz j).mp hj))

/-- An initial segment of length `rank z` consists precisely of the
indices strictly below `rank z`. -/
theorem inside_iff (z : Fin n) (i : Fin w) :
    R.inside z i ↔ i.val < R.rank z := by
  constructor
  · intro h
    have sub : Iic i ⊆ univ.filter (R.inside z) := fun j hj ↦
      mem_filter.mpr ⟨mem_univ _, R.earlier (mem_Iic.mp hj) h⟩
    have := card_le_card sub
    rw [Fin.card_Iic] at this
    exact this
  · intro h
    by_contra hn
    have sub : univ.filter (R.inside z) ⊆ Iio i := fun j hj ↦
      mem_Iio.mpr (lt_of_not_ge fun he ↦ hn (R.earlier he (mem_filter.mp hj).2))
    have := card_le_card sub
    rw [Fin.card_Iio] at this
    exact h.not_ge this

/-- Count separating rungs by subtracting the smaller initial
segment from the larger one. -/
private lemma distance_le_case (a b : Fin n) (h : R.rank a ≤ R.rank b) :
    R.distance a b = Nat.dist (R.rank a) (R.rank b) := by
  have inc (i : Fin w) (hi : R.inside a i) : R.inside b i :=
    (R.inside_iff b i).mpr (((R.inside_iff a i).mp hi).trans_le h)
  have sub : univ.filter (R.inside a) ⊆ univ.filter (R.inside b) :=
    fun i hi ↦ mem_filter.mpr ⟨mem_univ _, inc i (mem_filter.mp hi).2⟩
  have eq : (univ.filter fun i ↦ ¬ (R.inside a i ↔ R.inside b i)) =
      univ.filter (R.inside b) \ univ.filter (R.inside a) := by
    ext i
    have := inc i
    simp only [mem_filter, mem_univ, mem_sdiff, true_and]
    tauto
  rw [distance, eq, card_sdiff_of_subset sub, Nat.dist_eq_sub_of_le h]
  rfl

/-- KTW separation distance in either orientation of the annulus. -/
theorem distance_eq (a b : Fin n) : R.distance a b = Nat.dist (R.rank a) (R.rank b) := by
  rcases le_total (R.rank a) (R.rank b) with h | h
  · exact R.distance_le_case a b h
  · have sym : R.distance a b = R.distance b a := by
      unfold distance
      congr 1
      ext i
      simp only [mem_filter, iff_comm (a := R.inside a i) (b := R.inside b i)]
    rw [sym, Nat.dist_comm]
    exact R.distance_le_case b a h

#print axioms rank
#print axioms rank_le
#print axioms clock_bound
#print axioms inside_left
#print axioms flip_lt
#print axioms inside_right
#print axioms earlier
#print axioms inside_iff
#print axioms distance_le_case
#print axioms distance_eq

end GNRS.Chord.Rungs
