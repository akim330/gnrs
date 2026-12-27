import Proofs.Combinatorics.GNRSProblem

/-!
# Saturated edges in a finite cut law

The one-mass difference is bounded by the disagreement row by row.
If a prescribed height saturates the bound, every positive-weight row
increases along that oriented edge. Replacing null rows by zero makes this
true of every row. Complementing every bit then reverses the orientation
without changing any disagreement. These are the row operations of §8 of
`Research/GNRSChangingLengths.md`.
-/

noncomputable section
namespace GNRS.Assembly.Law
open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V} {T : Set V} {h : V → ℝ}
  (L : Law V) {x y : V}

/-- The total weight of rows containing the indicated vertex. -/
def oneMass (x : V) : ℝ := ∑ i, if L.bit i x = true then L.w i else 0

/-- All rows increase along the specified uphill edges, including rows
of weight zero. The height used to orient edges need not be the law's
one-mass function. -/
def RisesOn (G : SimpleGraph V) (T : Set V) (h : V → ℝ) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → h x < h y →
    ∀ i, L.bit i x = true → L.bit i y = true

/-- Assign constant false to null rows without changing the row type. -/
def clearNull : Law V :=
  { L with bit := fun i x => if 0 < L.w i then L.bit i x else false }

lemma clearNull_cost (x y : V) : L.clearNull.cost x y = L.cost x y := by
  apply sum_congr rfl
  intro i _
  by_cases hw : 0 < L.w i
  · simp only [clearNull, ite_eq_left hw]
  · have h := le_antisymm (not_lt.mp hw) (L.pos i)
    simp [clearNull, h]

lemma clearNull_oneMass (x : V) : L.clearNull.oneMass x = L.oneMass x := by
  apply sum_congr rfl
  intro i _
  by_cases hw : 0 < L.w i
  · simp only [clearNull, ite_eq_left hw]
  · have h := le_antisymm (not_lt.mp hw) (L.pos i)
    simp [clearNull, h]

/-- For saturation it suffices to give the upper bound by the specified
one-mass difference. The reverse inequality always holds. -/
theorem saturated (hs : L.cost x y ≤ L.oneMass y - L.oneMass x)
    (i : L.Ω) (hi : 0 < L.w i) (hx : L.bit i x = true) : L.bit i y = true := by
  unfold oneMass cost at hs
  rw [← sum_sub_distrib] at hs
  have hrow : ∀ j ∈ univ,
      (if L.bit j y = true then L.w j else 0) - (if L.bit j x = true then L.w j else 0) ≤
      if L.bit j x = L.bit j y then 0 else L.w j := by
    intro j _
    cases L.bit j x <;> cases L.bit j y <;> simp
    linarith only [L.pos j]
  have he := (sum_eq_sum_iff_of_le hrow).mp (le_antisymm (sum_le_sum hrow) hs) i (mem_univ i)
  cases hy : L.bit i y
  · simp [hx, hy] at he
    linarith
  · rfl

/-- Saturation of every uphill edge at once. -/
theorem clearNull_rises
    (hs : ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → h x < h y →
      L.cost x y ≤ L.oneMass y - L.oneMass x) :
    L.clearNull.RisesOn G T h := by
  intro x hx y hy e up i hi
  change (if 0 < L.w i then L.bit i x else false) = true at hi
  change (if 0 < L.w i then L.bit i y else false) = true
  split at hi
  · rename_i hp
    rw [ite_eq_left hp]
    exact L.saturated (hs x hx y hy e up) i hp hi
  · contradiction

/-- Flip every bit, preserving weights. -/
def flipRows : Law V := { L with bit := fun i x => !(L.bit i x) }

lemma flipRows_cost (x y : V) : L.flipRows.cost x y = L.cost x y := by
  have flip (a b : Bool) (w : ℝ) : (if (!a) = (!b) then 0 else w) =
      (if a = b then 0 else w) := by cases a <;> cases b <;> rfl
  exact sum_congr rfl (fun i _ => flip (L.bit i x) (L.bit i y) (L.w i))

/-- Apply the last operation of §8 when the local sign was negative. -/
theorem flipRows_rises (hr : L.RisesOn G T (fun v => -h v)) :
    L.flipRows.RisesOn G T h := by
  intro x hx y hy e up i
  have ht := hr y hy x hx e.symm (neg_lt_neg up) i
  change (!(L.bit i x)) = true → (!(L.bit i y)) = true
  cases hx' : L.bit i x <;> cases hy' : L.bit i y <;> simp [hx', hy'] at ht ⊢

#print axioms clearNull_cost
#print axioms clearNull_oneMass
#print axioms saturated
#print axioms clearNull_rises
#print axioms flipRows_cost
#print axioms flipRows_rises

end GNRS.Assembly.Law
