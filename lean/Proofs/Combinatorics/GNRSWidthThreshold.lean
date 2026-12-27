import Proofs.Combinatorics.GNRSWidthResidual

/-!
# Finite sweep intervals

A threshold law can be arbitrary away from the station. Its oriented
separation events on the station have exact interval lengths. More
generally, if every witnessing row has an active level at most `hi`
and an inactive level at least `lo`, its mass is bounded by the
interval length `hi-lo`. This is the finite form of the threshold
integration estimates in the station comparison.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset

variable {V : Type*} {B A : Set V} {π : V → V} {D : V → V → ℝ}
  {f u : V → ℝ} {p q v w : V} {F : (V → Bool) → ℝ}
  {L N : Law V} {a η : ℝ} {b c : V → Bool}

/-- Local sweep data with an unspecified additive constant. -/
structure Threshold (L : Law V) (B : Set V) (u : V → ℝ) : Prop where
  level : ∀ p ∈ B, ∀ q ∈ B, L.oneMass p - L.oneMass q = u p - u q
  nested : ∀ i, 0 < L.w i → Law.Nested B u (L.bit i)

/-- Unnormalized mass of a row event. -/
def amount (L : Law V) (E : (V → Bool) → Prop) : ℝ :=
  ∑ i, if E (L.bit i) then L.w i else 0

theorem amount_nonneg (L : Law V) (E : (V → Bool) → Prop) : 0 ≤ amount L E :=
  sum_nonneg fun i _ => by split; exact L.pos i; exact le_rfl

theorem amount_mono {E E' : (V → Bool) → Prop}
    (sub : ∀ i, 0 < L.w i → E (L.bit i) → E' (L.bit i)) :
    amount L E ≤ amount L E' := by
  apply sum_le_sum
  intro i _
  rcases (L.pos i).eq_or_lt with e | pos
  · simp [← e]
  by_cases hi : E (L.bit i)
  · rw [ite_eq_left hi, ite_eq_left (sub i pos hi)]
  · rw [ite_eq_right hi]
    split
    · exact pos.le
    · exact le_rfl

namespace Threshold

theorem of_sweep {r : ℝ} {g : V → ℝ} (sweep : L.Sweep r g) (same : Set.EqOn g u B) :
    Threshold L B u := by
  constructor
  · intro p hp q hq
    rw [sweep.oneMass, sweep.oneMass, same hp, same hq, add_sub_add_left_eq_sub]
  · intro i pos p hp q hq le
    apply sweep.chain i pos p (Set.mem_univ _) q (Set.mem_univ _)
    rw [same hp, same hq]
    exact le

theorem strict (h : Threshold L B u) {i : L.Ω} (pos : 0 < L.w i)
    (hp : p ∈ B) (hq : q ∈ B) (on : L.bit i p = true) (off : L.bit i q = false) :
    u q < u p := by
  by_contra! le
  have eq := h.nested i pos p hp q hq le on
  simp [off] at eq

theorem interval (h : Threshold L B u) (hp : p ∈ B) (hq : q ∈ B) (le : u q ≤ u p) :
    amount L (fun b => b p = true ∧ b q = false) = u p - u q := by
  rw [← h.level p hp q hq, Law.oneMass, Law.oneMass, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rcases (L.pos i).eq_or_lt with zero | pos
  · simp [← zero]
  have rise := h.nested i pos q hq p hp le
  cases a : L.bit i p <;> cases b : L.bit i q <;> simp [a, b] at rise ⊢

/-- A finite row event contained between two unspecified extrema.
The witness points may vary from row to row. -/
theorem between [Fintype V] (h : Threshold L B u) {lo hi : ℝ} (order : lo ≤ hi)
    {E : (V → Bool) → Prop}
    (inside : ∀ i, 0 < L.w i → E (L.bit i) →
      ∃ p ∈ B, ∃ q ∈ B, L.bit i p = true ∧ L.bit i q = false ∧ u p ≤ hi ∧ lo ≤ u q) :
    amount L E ≤ hi - lo := by
  by_cases some : ∃ i, 0 < L.w i ∧ E (L.bit i)
  · obtain ⟨i, pos, hit⟩ := some
    obtain ⟨p, hp, q, hq, on, off, top, bot⟩ := inside i pos hit
    obtain ⟨v, ⟨hv, high⟩, max⟩ :=
      Set.exists_max_image {v | v ∈ B ∧ u v ≤ hi} u (Set.toFinite _) ⟨p, hp, top⟩
    obtain ⟨w, ⟨hw, low⟩, min⟩ :=
      Set.exists_min_image {w | w ∈ B ∧ lo ≤ u w} u (Set.toFinite _) ⟨q, hq, bot⟩
    have vw := (min q ⟨hq, bot⟩).trans
      ((h.strict pos hp hq on off).le.trans (max p ⟨hp, top⟩))
    apply le_trans _ ((h.interval hv hw vw).trans_le (sub_le_sub high low))
    apply amount_mono
    intro j hj he
    obtain ⟨r, hr, s, hs, yes, no, up, down⟩ := inside j hj he
    refine ⟨h.nested j hj _ hr _ hv (max r ⟨hr, up⟩) yes, ?_⟩
    cases e : L.bit j w
    · rfl
    · have bit := h.nested j hj _ hw _ hs (min s ⟨hs, down⟩) e
      simp [no] at bit
  · have zero : amount L E = 0 := by
      apply sum_eq_zero
      intro i _
      split
      · rename_i hit
        exact (le_of_not_gt (fun pos => some ⟨i, pos, hit⟩)).antisymm (L.pos i)
      · rfl
    rw [zero]
    exact sub_nonneg.mpr order

#print axioms Threshold
#print axioms amount_nonneg
#print axioms amount_mono
#print axioms of_sweep
#print axioms strict
#print axioms interval
#print axioms between

end Threshold
end GNRS.Width
