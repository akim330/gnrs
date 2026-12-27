import Proofs.Combinatorics.GNRSWidthDensity

/-!
# Comparison of old and new station lists

The proof is entirely finite. After charging an old pattern to
one negative sweep per active anchor, fix each paying row and
sum the density estimates over the ordered anchor pairs and old
slots. Even if the same negative slot were used more than once,
the budget below absorbs that multiplicity.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset

variable {V : Type*} {B A : Set V} {π : V → V} {D : V → V → ℝ}
  {f u : V → ℝ} {p q v w : V} {F : (V → Bool) → ℝ}
  {L N : Law V} {a η : ℝ} {b c : V → Bool}

variable {H R : V → ℝ} {k m n : ℕ} {M β ℓ : ℝ} {I : Type} {s : Finset I}
  {U : I → V → ℝ} {old new : I → Law V} {σ : V → I}

/-- Integrate a finite sum of upper bounds holding on positive rows. -/
theorem integral_charges (L : Law V) (s : Finset V) (F : (V → Bool) → ℝ)
    (G : V → V → (V → Bool) → ℝ)
    (row : ∀ i, 0 < L.w i → F (L.bit i) ≤ ∑ v ∈ s, ∑ w ∈ s, G v w (L.bit i)) :
    L.integral F ≤ ∑ v ∈ s, ∑ w ∈ s, L.integral (G v w) := by
  have step : L.integral F ≤ ∑ i, L.w i * (∑ v ∈ s, ∑ w ∈ s, G v w (L.bit i)) := by
    apply sum_le_sum
    intro i _
    rcases (L.pos i).eq_or_lt with e | pos
    · simp [← e]
    · exact mul_le_mul_of_nonneg_left (row i pos) pos.le
  apply step.trans_eq
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_comm

theorem integral_nonneg (L : Law V) (res : Residual B f F) : 0 ≤ L.integral F :=
  sum_nonneg fun i _ => mul_nonneg (L.pos i) (res.nn _)

variable [Fintype V]

/-- A single old sweep uses at most `k²` times the per-pair budget
from the full new list. -/
theorem sweep_comparison (S : Station D H R A B π k m M β)
    (hM : 0 < M) (hℓ : 0 ≤ ℓ) (small : ℓ ≤ 1) (he : 0 < η) (ha : 0 < a)
    (tiny : 2 * η ≤ a) (diag : ∀ v, D v v = 0) (dist : ∀ v w, 0 ≤ D v w)
    (ratio : 6 + a / (50 * M * η) ≤ 2 ^ n) (mean : Field B D H f ℓ)
    (field : Field B D H u ℓ) (narrow : Narrow B π D f u η) (sweep : Threshold L B u)
    (neg : ∀ v ∈ A, σ v ∈ s ∧ Threshold (new (σ v)) B (tilt π D f a v))
    (res : Residual B f F) :
    L.integral F ≤ k * (k * (density m n M η a * (pool s new).integral F)) := by
  let G := fun v w => fee B π D f a F (new (σ v)) v w
  have row (i) (hi : 0 < L.w i) :
      F (L.bit i) ≤ ∑ v ∈ A.toFinset, ∑ w ∈ A.toFinset, G v w (L.bit i) := by
    apply res.groups S.anchor
    intro v hv
    exact group_cover res narrow ha he tiny (diag v) (dist v) S.anchor
      (sweep.nested i hi) (neg v hv).2
  apply (integral_charges L _ F G row).trans
  let c := density m n M η a * (pool s new).integral F
  have cost : 0 ≤ c := mul_nonneg (density_nonneg m n hM he ha) (integral_nonneg _ res)
  have size : (A.toFinset.card : ℝ) ≤ k := by
    exact_mod_cast (show A.toFinset.card ≤ k by rw [← Set.ncard_eq_toFinset_card']; exact S.size)
  have count (d : ℝ) (hd : 0 ≤ d) : (∑ _ ∈ A.toFinset, d) ≤ k * d := by
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right size hd
  apply le_trans _ (count (k * c) (mul_nonneg (Nat.cast_nonneg _) cost))
  apply sum_le_sum
  intro v hv
  apply le_trans _ (count c cost)
  apply sum_le_sum
  intro w _
  obtain ⟨mem, negv⟩ := neg v (Set.mem_toFinset.mp hv)
  apply (fee_bound S hM hℓ small he ha mean field narrow (Set.mem_toFinset.mp hv)
    (diag v) (dist v w) ratio sweep negv res).trans
  apply mul_le_mul_of_nonneg_left _ (density_nonneg _ _ hM he ha)
  rw [pool_integral]
  exact single_le_sum (fun j _ => integral_nonneg (new j) res) mem

/-- Article §9.4. The comparison is on all submodular tests of the
station trace, without a bound on the number of displayed points. -/
theorem station_comparison (S : Station D H R A B π k m M β)
    (hM : 0 < M) (hℓ : 0 ≤ ℓ) (small : ℓ ≤ 1) (he : 0 < η) (ha : 0 < a)
    (tiny : 2 * η ≤ a) (diag : ∀ v, D v v = 0) (dist : ∀ v w, 0 ≤ D v w)
    (ratio : 6 + a / (50 * M * η) ≤ 2 ^ n)
    (budget : s.card * (k * (k * density m n M η a)) ≤ 1)
    (mean : Field B D H f ℓ) (field : ∀ i ∈ s, Field B D H (U i) ℓ)
    (narrow : ∀ i ∈ s, Narrow B π D f (U i) η)
    (sweep : ∀ i ∈ s, Threshold (old i) B (U i))
    (neg : ∀ v ∈ A, σ v ∈ s ∧ Threshold (new (σ v)) B (tilt π D f a v))
    (mass : (pool s old).mass = (pool s new).mass)
    (one : ∀ x ∈ B, (pool s old).oneMass x = (pool s new).oneMass x) :
    (pool s old).Below (pool s new) B := by
  apply below_of_residual f mass one
  intro F res
  rw [pool_integral]
  apply le_trans (sum_le_sum (fun i hi => sweep_comparison S hM hℓ small he ha tiny
    diag dist ratio mean (field i hi) (narrow i hi) (sweep i hi) neg res))
  rw [sum_const, nsmul_eq_mul]
  have paid := mul_le_mul_of_nonneg_right budget (integral_nonneg (pool s new) res)
  simpa only [mul_assoc, one_mul] using paid

#print axioms integral_charges
#print axioms integral_nonneg
#print axioms sweep_comparison
#print axioms station_comparison

end GNRS.Width
