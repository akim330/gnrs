import Proofs.Combinatorics.GNRSWidthBracket

/-!
# Restriction to true vertices

This completes the use of the marker geometry. Restrict a law
preserving the marginal differences and the mandatory recording-bag
implications. Its lower estimates on true pairs are unchanged,
all true pairs satisfy the stronger global order threshold, and
the *whole* changing mass on every ball is bounded at once.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width.Display
open SimpleGraph Problem Assembly Finset

universe u

variable {V : Type u} {G : SimpleGraph V} {n k : ℕ} {l : V → V → ℝ}
  {T : Decomposition G n} {a : ℝ} {h : V → ℝ} (P : Display T l h k a)

  {x : V} {p q : P.X} {r c : ℝ} {L : Law P.X}

/-- Precisely the two invariants needed of a law on the extended
set, without a lower bound on separation. -/
structure Compatible (L : Law P.X) : Prop where
  diff : ∀ p q, L.oneMass p - L.oneMass q = P.H p - P.H q
  guarded : ∀ i, 0 < L.w i → P.Guarded (L.bit i)

/-- Restriction preserves row weights and does not merge coincident rows. -/
def restrict (L : Law P.X) : Law V := L.pullback Sum.inl

/-- Row-wise charge to a common bracket. A row of zero mass has
no order requirement. -/
theorem row_charge (hL : P.Compatible L) (hx : distance G l x x ≤ r) (br : P.Brackets x r p q)
    (i : L.Ω) :
    (if ∃ y, distance G l x y ≤ r ∧ L.bit i (.inl x) ≠ L.bit i (.inl y) then L.w i else 0) ≤
      (if L.bit i q = true then L.w i else 0) - (if L.bit i p = true then L.w i else 0) := by
  rcases (L.pos i).eq_or_lt with zero | pos
  · simp [← zero]
  have mon := br _ (hL.guarded i pos)
  obtain ⟨left, right⟩ := mon x hx
  split
  · rename_i varies
    obtain ⟨y, hy, ne⟩ := varies
    obtain ⟨yl, yr⟩ := mon y hy
    have low : L.bit i p ≠ true := fun h => ne ((left h).trans (yl h).symm)
    have high : L.bit i q = true := by
      cases e : L.bit i (.inl x)
      · cases f : L.bit i (.inl y)
        · exact (ne (e.trans f.symm)).elim
        · exact yr f
      · exact right e
    simp [high, low]
  · by_cases b : L.bit i p = true
    · simp [b, right (left b)]
    · simp only [ite_eq_right b, sub_zero]
      split <;> simp [pos.le]

variable [Fintype V]

/-- The ball may contain arbitrarily many vertices. Only its two
bracket columns enter the one-mass comparison. -/
theorem variation (hL : P.Compatible L) :
    Extend.Variation (P.restrict L) (distance G l) (upper k) := by
  intro x r hr
  obtain ⟨p, q, br, span⟩ := P.bracket x hr
  rw [← hL.diff, Law.oneMass, Law.oneMass, ← sum_sub_distrib] at span
  exact (sum_le_sum (s := univ) (fun i _ => P.row_charge hL ((P.hl.dist_zero P.gc _).trans_le hr) br i)).trans span

theorem upper_cost (hL : P.Compatible L) (x y : V) :
    (P.restrict L).cost x y ≤ upper k * distance G l x y := by
  let M := P.restrict L
  apply le_trans _ (P.variation hL x _ (P.hl.dist_nonneg P.gc x y))
  unfold Law.cost
  apply sum_le_sum
  intro i _
  by_cases eq : M.bit i x = M.bit i y
  · rw [ite_eq_left eq]
    split
    · exact M.pos i
    · exact le_rfl
  · have varies : ∃ z, distance G l x z ≤ distance G l x y ∧ M.bit i x ≠ M.bit i z :=
      ⟨y, le_rfl, eq⟩
    rw [ite_eq_right eq, ite_eq_left varies]

/-- The uniform upper bound depends only on the bag size. The
given lower constant passes through without loss. -/
theorem widthLaw (hL : P.Compatible L)
    (lower : ∀ x y, c * distance G l x y ≤ L.cost (.inl x) (.inl y)) :
    Extend.WidthLaw (distance G l) h a c (upper k) := by
  refine ⟨P.restrict L, ?_, P.upper_cost hL, lower, P.variation hL, ?_⟩
  · exact fun x y => hL.diff (.inl x) (.inl y)
  · intro i hi _ _ rise
    exact P.propagate (hL.guarded i hi) rise

#print axioms Compatible
#print axioms row_charge
#print axioms variation
#print axioms upper_cost
#print axioms widthLaw

end GNRS.Width.Display
