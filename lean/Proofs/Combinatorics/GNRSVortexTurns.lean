import Proofs.Combinatorics.GNRSFlagBoundary
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Traversing a boundary by alternating matching steps

For `sub:cut` in `Papers/gnrs-article.tex`, orient one boundary
component by choosing a starting flag. Traverse its matching pair
and then cross the next corner. Iterating this permutation visits
one flag per matching pair. The opposite orientation never occurs
in this orbit, since a reversal would force a fixed point of one
of the involutions. Mathlib's `Function.minimalPeriod` gives the
length of the cyclic order.
-/

noncomputable section
namespace GNRS.Vortex.FlagMap
open SimpleGraph Function

variable {W I : Type*} {G : SimpleGraph W} (D : FlagMap G I)
  (R : Set (Sym2 W))

/-- Move forward to the next matching pair in the chosen direction. -/
def turn : I → I := D.c ∘ D.mate R

lemma turn_injective : Function.Injective (D.turn R) :=
  D.c.injective.comp (Function.Involutive.injective (D.mate_mate R))

/-- A reversed traversal cannot begin at the same point. Shorten a
putative reversal by one matching pair at each end. An even length
would terminate at a fixed point of the edge matching and an odd
length at a fixed point of the corner matching. -/
lemma no_reversal (i : I) (n : ℕ) : (D.turn R)^[n] i ≠ D.mate R i := by
  induction n using Nat.twoStepInduction generalizing i with
  | zero => exact (D.mate_ne R i).symm
  | one => exact D.fc (D.mate R i)
  | more n ih _ =>
    intro h
    rw [iterate_succ_apply', iterate_succ_apply] at h
    apply ih (D.turn R i)
    apply (Function.Involutive.injective (D.mate_mate R))
    rw [D.mate_mate]
    exact (D.cc _).symm.trans (congrArg D.c h)

/-- No two forward iterates are opposite flags of a pair. -/
lemma directions (o : I) (m n : ℕ) :
    (D.turn R)^[m] o ≠ D.mate R ((D.turn R)^[n] o) := by
  intro h
  rcases le_total m n with he | he
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he
    rw [iterate_add_apply] at h
    exact D.no_reversal _ _ _ ((D.mate_mate R _).symm.trans (congrArg (D.mate R) h.symm))
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he
    rw [iterate_add_apply] at h
    exact D.no_reversal _ _ _ h

/-- The incoming flag at absolute time n. -/
def visit (o : I) (n : ℕ) := (D.turn R)^[n] o

@[simp] lemma visit_zero (o : I) : D.visit R o 0 = o := rfl

lemma visit_succ (o : I) (n : ℕ) :
    D.visit R o (n + 1) = D.c (D.mate R (D.visit R o n)) := iterate_succ_apply' _ _ _

@[simp] lemma place_visit (o : I) (n : ℕ) : D.place R (D.visit R o n) = D.place R o := by
  induction n with
  | zero => rfl
  | succ n ih => rw [D.visit_succ, D.place_c, D.place_mate, ih]

/-- Last index in the boundary order, using the convention of
`Polygon.rim`. The component has at least one matching pair. -/
def span (o : I) : ℕ := minimalPeriod (D.turn R) o - 1

variable [Finite I]

lemma span_period (o : I) : D.span R o + 1 = minimalPeriod (D.turn R) o := by
  exact Nat.sub_add_cancel (minimalPeriod_pos_of_mem_periodicPts
    ((D.turn_injective R).mem_periodicPts o))

lemma visit_period (o : I) : D.visit R o (D.span R o + 1) = o := by
  rw [D.span_period, visit, iterate_minimalPeriod]

lemma visit_mod (o : I) (n : ℕ) :
    D.visit R o (n % (D.span R o + 1)) = D.visit R o n := by
  rw [D.span_period, visit, iterate_mod_minimalPeriod_eq]
  rfl

lemma visit_inj (o : I) {m n : ℕ} (hm : m ≤ D.span R o) (hn : n ≤ D.span R o)
    (he : D.visit R o m = D.visit R o n) : m = n :=
  (iterate_eq_iterate_iff_of_lt_minimalPeriod
    ((Nat.lt_succ_of_le hm).trans_eq (D.span_period R o))
    ((Nat.lt_succ_of_le hn).trans_eq (D.span_period R o))).mp he

/-- Every visited flag has a preceding pair, with wrap-around at
the starting flag. -/
lemma visit_prev (o : I) (n : ℕ) :
    ∃ k, D.c (D.visit R o n) = D.mate R (D.visit R o k) := by
  cases n with
  | zero =>
    refine ⟨D.span R o, ?_⟩
    have h := D.visit_period R o
    rw [D.visit_succ] at h
    exact (congrArg D.c h.symm).trans (D.cc _)
  | succ n => exact ⟨n, by rw [D.visit_succ, D.cc]⟩

#print axioms turn_injective
#print axioms no_reversal
#print axioms directions
#print axioms visit_zero
#print axioms visit_succ
#print axioms place_visit
#print axioms span_period
#print axioms visit_period
#print axioms visit_mod
#print axioms visit_inj
#print axioms visit_prev

end GNRS.Vortex.FlagMap
