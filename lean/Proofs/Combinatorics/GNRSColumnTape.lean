import Proofs.Combinatorics.GNRSColumnChartLocal

/-!
# A common label space for every possible chart history

The product extensions in `GNRSColumnChartTransport` can be scheduled by
the number of height winners encountered by a point. Encode these winners
in reverse order. A chart that has not used the last sign reads by projection,
so the next height winner can be evaluated on exactly the same space.
Only histories within the declared length will be used.
-/

noncomputable section
namespace GNRS.Column
open MeasureTheory

/-- A measure space and the interpretation of a reverse list of winners. -/
structure Tape where
  Label : Type
  measurable : MeasurableSpace Label
  μ : Measure Label
  read : List HeightBranch → Chart μ

attribute [instance] Tape.measurable

namespace Tape

/-- One real coordinate and one initial fair sign. -/
def start : Tape where
  Label := ℝ × Bool
  measurable := inferInstance
  μ := (volume : Measure ℝ).prod Chart.fair
  read _ := Chart.initial

/-- Install one more independent sign for winners with exactly n previous
rebases. Every earlier branch keeps reading from the old coordinates. -/
def add (T : Tape) (n : ℕ) : Tape where
  Label := T.Label × Bool
  measurable := inferInstance
  μ := T.μ.prod Chart.fair
  read
    | [] => (T.read []).extend
    | B :: L => if L.length = n then (T.read L).record B else (T.read (B :: L)).extend

/-- The tape for a run of at most n steps. -/
def ofDepth : ℕ → Tape
  | 0 => start
  | n+1 => (ofDepth n).add n

/-- At the end of the tape, all shorter histories ignore the last sign. -/
lemma earlier (n : ℕ) {L : List HeightBranch} (hlen : L.length ≤ n) :
    ((ofDepth n).add n).read L = ((ofDepth n).read L).extend := by
  cases L with
  | nil => rfl
  | cons B L =>
    simp only [List.length_cons] at hlen
    have ne : L.length ≠ n := by omega
    simp only [add, ne, ↓reduceIte]
    rfl

/-- The next stored real coordinate agrees pointwise with the inverse
computed using the preceding sign. Only the sign of the new chart is fresh. -/
theorem moved {n : ℕ} (B : HeightBranch) {L : List HeightBranch} (hlen : L.length < n) :
    ((ofDepth n).read (B :: L)).Z = ((ofDepth n).read L).moved B := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [ofDepth, earlier n (Nat.le_of_lt_succ hlen)]
    by_cases e : L.length = n
    · simp only [add, e, ↓reduceIte]
      rfl
    · rw [earlier n (L := B :: L) (by simp; omega)]
      funext p
      exact congrFun (ih (by omega)) p.1

#print axioms ofDepth
#print axioms earlier
#print axioms moved

end Tape
end GNRS.Column
