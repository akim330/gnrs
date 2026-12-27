module

public import Proofs.Combinatorics.GNRSWidthGrowth

/-!
# A single choice of width parameters

Choose the number of slots and the sizes of the perturbations
simultaneously for both schedules. The free parameter `γ` is the
mandatory comparison threshold. No size or diameter of a concrete
graph occurs here.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Width

/-- The uniform parameters for every update on every station. -/
structure Setup (k m reserve : ℕ) (M β γ : ℝ) where
  slots : ℕ
  n : ℕ
  φ : ℝ
  ℓ : ℝ
  a : ℝ
  η : ℝ
  resolve : Resolution M β φ ℓ η n
  positive : 0 < slots
  enough : reserve + recordCount k m n * (blockSize k - 1) < slots
  amp : 0 < a
  small : ℓ ≤ γ
  list : 4 * a * slots ≤ ℓ
  slack : ℓ + 3 * a ≤ 1
  tiny : 2 * η ≤ a
  ratio : 6 + a / (50 * M * η) ≤ 2 ^ n
  budget : blockSize k * (k * (k * density m n M η a)) ≤ 1

/-- The working scale is chosen last, after the discrete sizes. -/
theorem setup (k m reserve : ℕ) {M β γ : ℝ} (hM : 1 ≤ M) (hb : 0 < β) (hg : 0 < γ) :
    Nonempty (Setup k m reserve M β γ) := by
  let φ := max 1 (3 * M / β)
  have factor : 3 * M ≤ φ * β := (div_le_iff₀ hb).mp (le_max_right _ _)
  have large : 1 ≤ φ := le_max_left _ _
  have hp := zero_lt_one.trans_le large
  obtain ⟨d, hN, hφ, enough, paid⟩ := sizes k m reserve hM φ
  let N := (2 : ℝ)^d
  have hn : 8 ≤ N := hN
  have npos : 0 < N := by positivity
  have n1 : 1 ≤ N := by linarith only [hn]
  have n2 : 1 ≤ N^2 := one_le_pow₀ n1
  let ℓ := min γ (1 / (2000 * φ * N^2))
  have hl : 0 < ℓ := by unfold ℓ; positivity
  have tiny : ℓ * (2000 * φ * N^2) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have e1 := le_mul_of_one_le_right (mul_nonneg hl.le hp.le) n2
  have e2 := le_mul_of_one_le_right hl.le large
  have lsmall : ℓ ≤ 1/2 := by linarith only [tiny, e1, e2]
  let a := ℓ / (10 * N)
  let η := a / N
  have ha : 0 < a := by unfold a; positivity
  have he : 0 < η := by unfold η; positivity
  have ea : a * (10 * N) = ℓ := div_mul_cancel₀ _ (by positivity)
  have ee : η * N = a := div_mul_cancel₀ _ npos.ne'
  have pow4 : (2 : ℝ)^(4*d) = N^4 := by rw [mul_comm, pow_mul]
  have pow : N ≤ (2 : ℝ)^(4*d) := by
    rw [pow4]
    exact le_self_pow₀ n1 (by norm_num)
  have prec : 200 * φ * ℓ^2 ≤ η := by
    apply le_of_mul_le_mul_right _ (show 0 < 10 * N^2 by positivity)
    linarith only [mul_le_mul_of_nonneg_right tiny hl.le, ea, congrArg (· * N) ee]
  have range : 10000 * φ * ℓ / η ≤ (2 : ℝ)^(4*d) := by
    have eq : 10000 * φ * ℓ / η = 100000 * φ * N^2 := by
      apply (div_eq_iff he.ne').mpr
      linarith only [congrArg (· * φ) ea, congrArg (· * (N * φ)) ee]
    rw [eq, pow4]
    have hh : 100000 * φ ≤ N := hφ
    calc
      _ ≤ N * N^2 := mul_le_mul_of_nonneg_right hh (sq_nonneg _)
      _ = N^3 := by ring
      _ ≤ N^4 := pow_le_pow_right₀ n1 (by norm_num)
  refine ⟨2^d, 4*d, φ, ℓ, a, η, ⟨hM, hb, large, factor, hl, ?_, he, prec, range⟩,
    by positivity, enough, ha, min_le_left _ _, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [tiny, e1]
  · rw [Nat.cast_pow, Nat.cast_ofNat]
    change 4 * a * N ≤ ℓ
    linarith only [ea, hl]
  · linarith only [ea, lsmall, mul_le_mul_of_nonneg_left n1 ha.le]
  · linarith only [ee, mul_le_mul_of_nonneg_left hn he.le, he]
  · apply le_trans _ pow
    have hm := zero_lt_one.trans_le hM
    have le : a / (50 * M * η) ≤ N / 50 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [ee, mul_le_mul_of_nonneg_right hM (mul_pos npos he).le]
    linarith only [le, hn]
  · have eq : density m (4*d) M η a =
        2 * ((m * (4*d+1) + 1 : ℕ) : ℝ) * (600*M+1) / N := by
      unfold density
      rw [← ee]
      field_simp
    rw [eq, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ npos, one_mul]
    unfold N
    linarith only [paid]

end GNRS.Width
