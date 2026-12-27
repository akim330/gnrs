import Proofs.Combinatorics.GNRSWidthCopy

/-!
# Mass on both sides of a threshold inside one station interval

For a chain of columns, a column whose mass stays at distance
`g > 0` from the station masses and both endpoints splits one
specific station pattern. Each side of that split has mass at
least `g`. Including one more column in the station gives the
two-column estimate with the same argument.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset

variable {V : Type*} {L : Law V} {X : Set V} {x y : V} {g : ℝ}

/-- Distance to every station level including the two interval ends,
expressed directly in terms of one-masses. -/
structure Gap (L : Law V) (X : Set V) (x : V) (g : ℝ) : Prop where
  low : g ≤ L.oneMass x
  high : g ≤ L.mass - L.oneMass x
  apart : ∀ y ∈ X, g ≤ |L.oneMass x - L.oneMass y|

/-- Pattern just around the tested level, characterized without a
choice of sorted ordering or tie-breaking. -/
def Window (L : Law V) (X : Set V) (x : V) (i : L.Ω) : Prop :=
  ∀ y ∈ X, L.bit i y = true ↔ L.oneMass x < L.oneMass y

/-- Count an active or inactive part on the indicated pattern. -/
def slice (L : Law V) (X : Set V) (x : V) (b : Bool) (i : L.Ω) : ℝ :=
  if Window L X x i ∧ L.bit i x = b then L.w i else 0

theorem slice_nonneg (L : Law V) (X : Set V) (x : V) (b : Bool) (i : L.Ω) :
    0 ≤ slice L X x b i := by
  unfold slice
  split
  · exact L.pos _
  · exact le_rfl

/-- When the tested column is active, all larger station columns are
already active. Only the smaller columns need to be excluded. -/
theorem active_window (ch : Chain L (insert x X)) (i : L.Ω) (pos : 0 < L.w i)
    (on : L.bit i x = true)
    (lower : ∀ y ∈ X, L.oneMass y ≤ L.oneMass x → L.bit i y ≠ true) : Window L X x i := by
  intro y hy
  exact ⟨fun h => lt_of_not_ge (fun e => lower y hy e h), fun lt =>
    ch.ordered (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hy) lt.le i pos on⟩

/-- The inactive side is controlled by the least strictly higher column. -/
theorem inactive_window (ch : Chain L (insert x X)) (i : L.Ω) (pos : 0 < L.w i)
    (off : L.bit i x = false)
    (upper : ∀ y ∈ X, L.oneMass x < L.oneMass y → L.bit i y = true) : Window L X x i := by
  intro y hy
  refine ⟨fun h => lt_of_not_ge (fun e => ?_), upper y hy⟩
  have on := ch.ordered (Set.mem_insert_of_mem _ hy) (Set.mem_insert _ _) e i pos h
  simp [off] at on

variable [Fintype V]

/-- Lower slice. When there is no smaller station level every active
row has the indicated pattern. -/
theorem Gap.active (gap : Gap L X x g) (ch : Chain L (insert x X)) :
    g ≤ ∑ i, slice L X x true i := by
  let S := {y | y ∈ X ∧ L.oneMass y ≤ L.oneMass x}
  by_cases exist : S.Nonempty
  · obtain ⟨y, ⟨hy, le⟩, best⟩ := Set.exists_max_image S L.oneMass (Set.toFinite _) exist
    have lower := gap.apart y hy
    rw [abs_of_nonneg (sub_nonneg.mpr le), Law.oneMass, Law.oneMass,
      ← sum_sub_distrib] at lower
    apply lower.trans
    apply sum_le_sum
    intro i _
    have nn := slice_nonneg L X x true i
    rcases (L.pos i).eq_or_lt with e | pos
    · simpa [← e] using nn
    by_cases on : L.bit i x = true
    · rw [ite_eq_left on]
      by_cases hyi : L.bit i y = true
      · rw [ite_eq_left hyi, sub_self]
        exact nn
      have win : Window L X x i := active_window ch i pos on (by
        intro z hz hz' bit
        exact hyi (ch.ordered (Set.mem_insert_of_mem _ hz) (Set.mem_insert_of_mem _ hy)
          (best z ⟨hz, hz'⟩) i pos bit))
      rw [ite_eq_right hyi, sub_zero, slice, ite_eq_left (And.intro win on)]
    · rw [ite_eq_right on]
      split <;> linarith only [nn, pos]
  · apply gap.low.trans
    apply sum_le_sum
    intro i _
    rcases (L.pos i).eq_or_lt with e | pos
    · simpa [← e] using slice_nonneg L X x true i
    by_cases on : L.bit i x = true
    · have win := active_window ch i pos on (by
        intro y hy le
        exact (exist ⟨y, hy, le⟩).elim)
      rw [ite_eq_left on, slice, ite_eq_left (And.intro win on)]
    · rw [ite_eq_right on]
      exact slice_nonneg _ _ _ _ _

/-- Upper slice, including the case when there is no larger station level. -/
theorem Gap.inactive (gap : Gap L X x g) (ch : Chain L (insert x X)) :
    g ≤ ∑ i, slice L X x false i := by
  let S := {y | y ∈ X ∧ L.oneMass x < L.oneMass y}
  by_cases exist : S.Nonempty
  · obtain ⟨y, ⟨hy, lt⟩, best⟩ := Set.exists_min_image S L.oneMass (Set.toFinite _) exist
    have upper := gap.apart y hy
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr lt.le), Law.oneMass, Law.oneMass,
      ← sum_sub_distrib] at upper
    apply upper.trans
    apply sum_le_sum
    intro i _
    have nn := slice_nonneg L X x false i
    rcases (L.pos i).eq_or_lt with e | pos
    · simpa [← e] using nn
    cases off : L.bit i x
    · by_cases hyi : L.bit i y = true
      · have win := inactive_window ch i pos off (by
          intro z hz hz'
          exact ch.ordered (Set.mem_insert_of_mem _ hy) (Set.mem_insert_of_mem _ hz)
            (best z ⟨hz, hz'⟩) i pos hyi)
        simp [slice, win, off, hyi]
      · simpa [hyi] using nn
    · rw [ite_eq_left rfl]
      split <;> linarith only [nn, pos]
  · have upper := gap.high
    rw [Law.mass, Law.oneMass, ← sum_sub_distrib] at upper
    apply upper.trans
    apply sum_le_sum
    intro i _
    have nn := slice_nonneg L X x false i
    rcases (L.pos i).eq_or_lt with e | pos
    · simpa [← e] using nn
    cases off : L.bit i x
    · have win := inactive_window ch i pos off (by
        intro y hy lt
        exact (exist ⟨y, hy, lt⟩).elim)
      simp [slice, win, off]
    · simpa using nn

#print axioms Gap
#print axioms slice_nonneg
#print axioms active_window
#print axioms inactive_window
#print axioms Gap.active
#print axioms Gap.inactive

end GNRS.Width
