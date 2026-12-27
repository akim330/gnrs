import Proofs.Combinatorics.GNRSMarkedLaw
import Proofs.Combinatorics.GNRSMarkingDrop

/-!
# Directed and symmetric bounds for marked bits

Prove the full radius-`2R` form of `lem:hit` of
`Papers/gnrs-article.tex`. Its directed conclusion `eq:hitdrop` is
independent of the conclusion `eq:hits` about disagreements. Each
ordered drop is a sum of two exclusive masses, according to the reference
bit. In the negative experiment the order of these two columns reverses.
-/

noncomputable section
namespace GNRS
open Finset Real Assembly

namespace Assembly.Law
variable {V : Type*} (L : Law V)

/-- Mass of rows which are one in the first column and zero in the
second. -/
def dropMass (x y : V) : ℝ :=
  ∑ i, if L.bit i x = true ∧ L.bit i y = false then L.w i else 0

lemma drop_add (x y : V) : L.dropMass x y + L.dropMass y x = L.cost x y := by
  unfold dropMass cost
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases L.bit i x <;> cases L.bit i y <;> simp

lemma drop_flip (x y : V) : L.flipRows.dropMass x y = L.dropMass y x := by
  have flip (a b : Bool) (w : ℝ) :
      (if (!a) = true ∧ (!b) = false then w else 0) =
        (if b = true ∧ a = false then w else 0) := by
    cases a <;> cases b <;> simp
  exact sum_congr rfl fun i _ => flip (L.bit i x) (L.bit i y) (L.w i)

lemma drop_scale (a : ℝ) (ha : 0 ≤ a) (x y : V) :
    (L.scale a ha).dropMass x y = a * L.dropMass x y := by
  simp only [dropMass, scale, mul_sum, mul_ite, mul_zero]
  rfl

lemma drop_plus (M : Law V) (x y : V) :
    (L.plus M).dropMass x y = L.dropMass x y + M.dropMass x y := by
  change (∑ i : L.Ω ⊕ M.Ω, if Sum.elim L.bit M.bit i x = true ∧
    Sum.elim L.bit M.bit i y = false then Sum.elim L.w M.w i else 0) = _
  rw [Fintype.sum_sum_type]
  rfl

end Assembly.Law

namespace Marking
variable {V : Type*} (L : Law V) (R : ℝ) (p : V)

/-- Each tested event fits in two units of the marking radius. -/
lemma event_two (hr : 0 < R) {x : V} (hx : L.cost x p ≤ 2 * R) :
    mass (units L R) (positive L p x) ≤ 2 ∧ mass (units L R) (negative L p x) ≤ 2 := by
  have h := (split_mass L R p x).le.trans ((div_le_iff₀ hr).mpr hx)
  have hw := units_nonneg L R hr
  exact ⟨(le_add_of_nonneg_right (mass_nonneg _ _ hw)).trans h,
    (le_add_of_nonneg_left (mass_nonneg _ _ hw)).trans h⟩

/-- Membership of the reference point partitions the directed drop
without ever counting the opposite direction. -/
lemma split_drop (x y : V) :
    loss (units L R) (positive L p x) (positive L p y) +
      loss (units L R) (negative L p y) (negative L p x) = L.dropMass x y / R := by
  unfold loss units positive negative Law.dropMass
  rw [← sum_add_distrib, sum_div]
  apply sum_congr rfl
  intro i _
  cases L.bit i p <;> cases L.bit i x <;> cases L.bit i y <;> simp

variable [DecidableEq L.Ω] (hr : 0 < R)

/-- A sample records misses. Thus its drop from `y` to `x` is a hit of
the event at `x` together with a miss at `y`. -/
lemma sample_drop {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (A : V → ι → Bool) {x y : V}
    (hx : mass w (A x) ≤ 2) (hy : mass w (A y) ≤ 2) :
    exp (-4) * loss w (A x) (A y) ≤ (sample w hw A).dropMass y x ∧
      (sample w hw A).dropMass y x ≤ loss w (A x) (A y) :=
  drop_bounds w (A x) (A y) hw hx hy

/-- Both ordered bounds, with the same multiplicative constants as
the subsequent symmetric estimate. -/
theorem marked_drop {x y : V} (hx : L.cost x p ≤ 2 * R) (hy : L.cost y p ≤ 2 * R) :
    exp (-4) / (2 * R) * L.dropMass x y ≤ (marked L R p hr).dropMass x y ∧
      (marked L R p hr).dropMass x y ≤ L.dropMass x y / (2 * R) := by
  obtain ⟨hx₁, hx₂⟩ := event_two L R p hr hx
  obtain ⟨hy₁, hy₂⟩ := event_two L R p hr hy
  obtain ⟨l₁, u₁⟩ := sample_drop _ (units_nonneg L R hr) (positive L p) hx₁ hy₁
  obtain ⟨l₂, u₂⟩ := sample_drop _ (units_nonneg L R hr) (negative L p) hy₂ hx₂
  rw [marked, Law.drop_scale, Law.drop_plus, Law.drop_flip,
    show exp (-4) / (2 * R) * L.dropMass x y = exp (-4) / 2 * (L.dropMass x y / R) by ring,
    show L.dropMass x y / (2 * R) = (L.dropMass x y / R) / 2 by ring,
    ← split_drop L R p x y]
  constructor
  · linarith only [l₁, l₂]
  · linarith only [u₁, u₂]

/-- Recover disagreement by summing the two possible directions. -/
theorem marked_two {x y : V} (hx : L.cost x p ≤ 2 * R) (hy : L.cost y p ≤ 2 * R) :
    exp (-4) / (2 * R) * L.cost x y ≤ (marked L R p hr).cost x y ∧
      (marked L R p hr).cost x y ≤ L.cost x y / (2 * R) := by
  rw [← L.drop_add, ← Law.drop_add, mul_add, add_div]
  obtain ⟨l₁, u₁⟩ := marked_drop L R p hr hx hy
  obtain ⟨l₂, u₂⟩ := marked_drop L R p hr hy hx
  exact ⟨add_le_add l₁ l₂, add_le_add u₁ u₂⟩

/-- The common sampling preserves all column implications, even on
individual samples of zero probability. -/
theorem marked_preserve (x y : V) (h : ∀ i, L.bit i x = true → L.bit i y = true)
    (r : (marked L R p hr).Ω) :
    (marked L R p hr).bit r x = true → (marked L R p hr).bit r y = true := by
  cases r with
  | inl s =>
    have hm : miss (positive L p y) s = true → miss (positive L p x) s = true := by
      apply miss_anti
      intro i hi
      simp only [positive, Bool.and_eq_true] at hi ⊢
      exact ⟨h i hi.1, hi.2⟩
    change (!miss (positive L p x) s) = true → (!miss (positive L p y) s) = true
    cases hx : miss (positive L p x) s <;> cases hy : miss (positive L p y) s <;>
      simp [hx, hy] at hm ⊢
  | inr s =>
    apply miss_anti (negative L p y) (negative L p x)
    intro i hi
    simp only [negative, Bool.and_eq_true] at hi ⊢
    refine ⟨hi.1, ?_⟩
    have hi' := hi.2
    have hxy := h i
    cases hx : L.bit i x <;> cases hy : L.bit i y <;> simp [hx, hy] at hi' hxy ⊢

omit [DecidableEq L.Ω] in
/-- Lemma 2.1 of the article. The directed and symmetric bounds, and
all row implications, hold for the same finite sample space. -/
theorem hit {T : Set V} (hR : 0 < R) (radius : ∀ x ∈ T, L.cost x p ≤ 2 * R) :
    ∃ M : Law V, M.mass = 1 ∧
      (∀ x ∈ T, ∀ y ∈ T, exp (-4) / (2 * R) * L.cost x y ≤ M.cost x y ∧
        M.cost x y ≤ L.cost x y / (2 * R) ∧ M.dropMass x y ≤ L.dropMass x y / (2 * R)) ∧
      ∀ x y, (∀ i, L.bit i x = true → L.bit i y = true) →
        ∀ r, M.bit r x = true → M.bit r y = true := by
  classical
  refine ⟨marked L R p hR, marked_mass _ _ _ _, ?_, marked_preserve L R p hR⟩
  intro x hx y hy
  obtain ⟨h₁, h₂⟩ := marked_two L R p hR (radius x hx) (radius y hy)
  exact ⟨h₁, h₂, (marked_drop L R p hR (radius x hx) (radius y hy)).2⟩

#print axioms Law.drop_add
#print axioms Law.drop_flip
#print axioms Law.drop_scale
#print axioms Law.drop_plus
#print axioms event_two
#print axioms split_drop
#print axioms sample_drop
#print axioms marked_drop
#print axioms marked_two
#print axioms marked_preserve
#print axioms hit

end Marking
end GNRS
