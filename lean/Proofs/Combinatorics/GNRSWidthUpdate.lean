import Proofs.Combinatorics.GNRSWidthPlan

/-!
# The paired field update

Store one plus and one minus copy of every distance field around
the mean. The remaining pair carries the freshly drawn coefficients.
Opposite signs give exact cancellation for every realization, so the
assembly list bound controls all later preparations on every branch.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset Relation

variable {V : Type*} [PseudoMetricSpace V] {A B : Set V} {π : V → V}
  {H R : V → ℝ} {k m r : ℕ} {M β γ : ℝ} {C : Setup k m r M β γ}
variable {T : Room H} {Z : Deck C T} {S : Station dist H R A B π k m M β}

namespace Plan
variable (P : Plan Z S) (g : V → ℝ)

/-- Half of each signed deviation from the mean, before applying
the sign. The zero index carries the fresh perturbation. -/
def shift (j : Fin (k+1)) (x : V) : ℝ := C.a * Fin.cases g P.tilts.value j x

/-- The replacement field list. -/
def change (i : C.Index) : V → ℝ :=
  if hi : i ∈ P.slots then P.mean +
    Sum.elim (P.shift g) (-(P.shift g)) (P.order.symm ⟨i, hi⟩)
  else Z.field i

theorem outside {i : C.Index} (hi : i ∉ P.slots) : P.change g i = Z.field i := by
  rw [change, dite_eq_right hi]

theorem changed (j : Fin (k+1) ⊕ Fin (k+1)) :
    P.change g (P.order j) = P.mean + Sum.elim (P.shift g) (-(P.shift g)) j := by
  rw [change, dite_eq_left (P.order j).property]
  simp only [Subtype.coe_eta, Equiv.symm_apply_apply]

theorem cancellation (x : V) :
    (∑ i ∈ P.slots, P.change g i x) = P.slots.card * P.mean x := by
  let f (i : P.slots) := P.change g i.val x
  have one (j : Fin (k+1)) : f (P.order (.inl j)) + f (P.order (.inr j)) = 2 * P.mean x := by
    simp only [f, P.changed, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.neg_apply]
    ring
  rw [← sum_coe_sort P.slots (fun i => P.change g i x), ← P.order.sum_comp f,
    Fintype.sum_sum_type, ← sum_add_distrib]
  simp only [one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    P.card, blockSize, Nat.cast_mul, Nat.cast_ofNat]
  ring

variable {g}

/-- Uniform size and Lipschitz bounds for one unsigned deviation. -/
theorem shift_bounds (hg : Free dist B g) (j : Fin (k+1)) :
    (∀ x, |P.shift g j x| ≤ 4 * C.a * T.size) ∧
    ∀ x y, |P.shift g j x - P.shift g j y| ≤ 4 * C.a * dist x y := by
  have a := C.amp
  let e : V → ℝ := Fin.cases g P.tilts.value j
  have h : (∀ x, |e x| ≤ 4 * T.size) ∧ ∀ x y, |e x - e y| ≤ 4 * dist x y := by
    unfold e
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.cases_zero]
      constructor
      · intro x
        rw [abs_of_nonneg (hg.nonneg x)]
        linarith only [hg.bound T.diam x, T.pos]
      · intro x y
        linarith only [hg.lip x y, dist_nonneg (x := x) (y := y)]
    | succ i =>
      simp only [Fin.cases_succ]
      constructor
      · intro x
        linarith only [P.tilts.bound i x, T.pos]
      · intro x y
        linarith only [P.tilts.lip i x y, dist_nonneg (x := x) (y := y)]
  constructor
  · intro x
    rw [shift, abs_mul, abs_of_pos a]
    linarith only [mul_le_mul_of_nonneg_left (h.1 x) a.le]
  · intro x y
    rw [shift, shift, ← mul_sub, abs_mul, abs_of_pos a]
    linarith only [mul_le_mul_of_nonneg_left (h.2 x y) a.le]

theorem changed_bounds (hg : Free dist B g) {i : C.Index} (hi : i ∈ P.slots) :
    (∀ x, |P.change g i x - P.mean x| ≤ 4 * C.a * T.size) ∧
    ∀ x y, |(P.change g i x - P.mean x) - (P.change g i y - P.mean y)| ≤
      4 * C.a * dist x y := by
  rw [change, dite_eq_left hi]
  cases P.order.symm ⟨i,hi⟩ with
  | inl j =>
    simpa only [Sum.elim_inl, Pi.add_apply, add_sub_cancel_left] using P.shift_bounds hg j
  | inr j =>
    simp only [Sum.elim_inr, Pi.add_apply, Pi.neg_apply, add_sub_cancel_left, abs_neg, neg_sub_neg]
    exact ⟨(P.shift_bounds hg j).1, fun x y => by
      rw [abs_sub_comm]
      exact (P.shift_bounds hg j).2 x y⟩

theorem legal (hg : Free dist B g) :
    Slots.Update (4*C.a) (4*C.a*T.size) Z.field (P.change g) :=
  ⟨P.slots, P.mean, fun _ hi => P.outside g hi, P.sum, P.cancellation g,
    fun _ hi => (P.changed_bounds hg hi).1, fun _ hi => (P.changed_bounds hg hi).2⟩

/-- Descending list after the fresh coefficients are revealed. -/
def commit (hg : Free dist B g) : Deck C T :=
  ⟨P.change g, Z.history.tail (P.legal hg)⟩

theorem plus_level (hg : Free dist B g) :
    (P.commit hg).level P.plus = shifted P.base C.a g := by
  funext x
  change H x + P.change g (P.order (.inl 0)) x = _
  rw [P.changed]
  simp [shift, base, shifted, add_assoc]

theorem frozen (hg : Free dist B g) {i : C.Index} (hi : i ∉ P.slots) :
    (P.commit hg).field i = Z.field i := P.outside g hi

#print axioms outside
#print axioms changed
#print axioms cancellation
#print axioms shift_bounds
#print axioms changed_bounds
#print axioms legal
#print axioms commit
#print axioms plus_level
#print axioms frozen

end Plan
end GNRS.Width
