import Proofs.Combinatorics.GNRSWidthCrowding

/-!
# Bounding the total charge on one negative sweep row

After fixing a negative row, the union estimate for the old
threshold intervals cancels the reciprocal scale in the fee.
All factors in the resulting bound are independent of the graph,
the actual marker count and the particular anchor separation.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset

variable {V : Type*} {B A : Set V} {π : V → V} {D : V → V → ℝ}
  {f u : V → ℝ} {p q v w : V} {F : (V → Bool) → ℝ}
  {L N : Law V} {a η : ℝ} {b c : V → Bool}

variable {H R : V → ℝ} {k m n : ℕ} {M β ℓ : ℝ}

/-- One group and one paying anchor for one selected old slot. -/
def density (m n : ℕ) (M η a : ℝ) : ℝ :=
  2 * ((m * (n + 1) + 1 : ℕ) : ℝ) * (600 * M + 1) * η / a

theorem density_nonneg (m n : ℕ) (hM : 0 < M) (he : 0 < η) (ha : 0 < a) :
    0 ≤ density m n M η a := by
  unfold density
  positivity

theorem amount_union (s : Finset V) (E : V → (V → Bool) → Prop)
    {event : (V → Bool) → Prop}
    (cover : ∀ i, 0 < L.w i → event (L.bit i) → ∃ p ∈ s, E p (L.bit i)) :
    amount L event ≤ ∑ p ∈ s, amount L (E p) := by
  unfold amount
  rw [sum_comm (s := s)]
  apply sum_le_sum
  intro i _
  have nn (p) (_ : p ∈ s) : 0 ≤ if E p (L.bit i) then L.w i else 0 := by
    split
    · exact L.pos _
    · exact le_rfl
  rcases (L.pos i).eq_or_lt with zero | pos
  · simp [← zero]
  by_cases hit : event (L.bit i)
  · obtain ⟨p, hp, yes⟩ := cover i pos hit
    rw [ite_eq_left hit]
    simpa only [ite_eq_left yes] using single_le_sum nn hp
  · rw [ite_eq_right hit]
    exact sum_nonneg nn

/-- The bound on one fixed new row. -/
theorem row_density [Fintype V] (S : Station D H R A B π k m M β)
    (hM : 0 < M) (hℓ : 0 ≤ ℓ) (small : ℓ ≤ 1) (he : 0 < η) (ha : 0 < a)
    (mean : Field B D H f ℓ) (old : Field B D H u ℓ) (narrow : Narrow B π D f u η)
    (hv : v ∈ A) (diag : D v v = 0) (hd : 0 ≤ D v w)
    (ratio : 6 + a / (50 * M * η) ≤ 2 ^ n) (sweep : Threshold L B u)
    (neg : Law.Nested B (tilt π D f a v) c) :
    rate a (D v w) * amount L (fun b => Shared B π f v w b c) ≤ density m n M η a := by
  rcases hd.eq_or_lt with zero | pos
  · simp only [rate, ← zero, mul_zero, div_zero, zero_mul]
    exact density_nonneg _ _ hM he ha
  let C := candidates B π f R v w (η * D v w) c
  let s := insert v C.toFinset
  let W := (600 * M + 1) * (η * D v w)
  have window : 0 ≤ W := by unfold W; positivity
  have size : s.card ≤ m * (n + 1) + 1 := by
    apply (card_insert_le v C.toFinset).trans
    rw [← Set.ncard_eq_toFinset_card']
    exact Nat.add_le_add_right
      (candidate_count S hv hM hℓ small mean diag pos he ratio neg) 1
  have bound : amount L (fun b => Shared B π f v w b c) ≤
      ((m * (n + 1) + 1 : ℕ) : ℝ) * W := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) window)
    apply le_trans (amount_union s (band B u M (η * D v w)) ?_)
    · exact (sum_le_sum (fun p _ => band_bound sweep hM (mul_pos he pos) p)).trans_eq
        (by rw [sum_const, nsmul_eq_mul])
    · intro i hi hit
      obtain ⟨z, hz, hz'⟩ := locate S hM hℓ small old narrow he pos (sweep.nested i hi) hit
      exact ⟨z, by simpa [s, C] using hz, hz'⟩
  apply (mul_le_mul_of_nonneg_left bound (show 0 ≤ rate a (D v w) by
    unfold rate; positivity)).trans_eq
  unfold W rate density
  field_simp

/-- Interchange the two finite row sums before applying the bound. -/
theorem fee_exchange (B : Set V) (π : V → V) (D : V → V → ℝ) (f : V → ℝ) (a : ℝ)
    (F : (V → Bool) → ℝ) (L N : Law V) (v w : V) :
    L.integral (fee B π D f a F N v w) =
    ∑ j, N.w j * F (N.bit j) *
      (rate a (D v w) * amount L (fun b => Shared B π f v w b (N.bit j))) := by
  simp only [Law.integral, fee, amount, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split <;> ring

/-- One old sweep's contribution through one ordered anchor pair. -/
theorem fee_bound [Fintype V] (S : Station D H R A B π k m M β)
    (hM : 0 < M) (hℓ : 0 ≤ ℓ) (small : ℓ ≤ 1) (he : 0 < η) (ha : 0 < a)
    (mean : Field B D H f ℓ) (old : Field B D H u ℓ) (narrow : Narrow B π D f u η)
    (hv : v ∈ A) (diag : D v v = 0) (hd : 0 ≤ D v w)
    (ratio : 6 + a / (50 * M * η) ≤ 2 ^ n) (sweep : Threshold L B u)
    (neg : Threshold N B (tilt π D f a v)) (res : Residual B f F) :
    L.integral (fee B π D f a F N v w) ≤ density m n M η a * N.integral F := by
  rw [fee_exchange, mul_comm, Law.integral, sum_mul]
  apply sum_le_sum
  intro j _
  rcases (N.pos j).eq_or_lt with zero | pos
  · simp [← zero]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg pos.le (res.nn _))
  exact row_density S hM hℓ small he ha mean old narrow hv diag hd ratio sweep
    (neg.nested _ pos)

#print axioms density_nonneg
#print axioms amount_union
#print axioms row_density
#print axioms fee_exchange
#print axioms fee_bound

end GNRS.Width
