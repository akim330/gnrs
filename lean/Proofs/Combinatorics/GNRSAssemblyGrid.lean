import Proofs.Combinatorics.GNRSAssemblyScheduleNoise
import Mathlib.Data.Fintype.Pi

/-!
# Simultaneous avoidance on a product of finite grids

Section 8 (`sub:noise`) of `Papers/gnrs-article.tex`. Freeze the
preparation before the fresh grid coefficients are chosen. For each
station vertex the bad comparisons are counted on fibers of one
coordinate, which may be different for every vertex. We use Mathlib's
`Equiv.funSplitAt` to implement this conditioning and
`Finset.card_biUnion_le` for the union bound. The strict failure
inequality actually allows at most two grid points per fiber.
-/

noncomputable section
namespace GNRS.Assembly.Schedule
open Finset

variable {I V : Type*} {k : ℕ}

/-- Uniform grid including both endpoints. A translate by one for the
launch coefficient is absorbed into the affine intercept. -/
def grid (j : Fin (8*k)) : ℝ := (j.val : ℝ) / (8 * (k : ℝ) - 1)

/-- At the threshold of the article, two bad coefficients are fewer
than two grid spacings apart. This works for either slope sign. -/
private lemma close {a b r : ℝ} (hk : 0 < k) (hr : 0 < r)
    (ha : 8 * (k : ℝ) * r ≤ |a|) {i j : Fin (8*k)}
    (hi : |a * grid i + b| < r) (hj : |a * grid j + b| < r) :
    j.val < i.val + 2 := by
  have k1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have den : 0 < 8 * (k : ℝ) - 1 := by linarith
  by_contra! far
  have far' : (i.val : ℝ) + 2 ≤ (j.val : ℝ) := by exact_mod_cast far
  have step : 2 ≤ (8 * (k : ℝ) - 1) * (grid j - grid i) := by
    rw [grid,grid,← sub_div,mul_div_cancel₀ _ den.ne']
    linarith
  have high : 2*r ≤ |a * grid j + b - (a * grid i + b)| := by
    rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul]
    calc
      _ ≤ (8 * (k : ℝ) - 1) * r * |grid j - grid i| := by
        have d := mul_le_mul_of_nonneg_left (le_abs_self (grid j - grid i)) den.le
        linarith only [mul_le_mul_of_nonneg_right (step.trans d) hr.le]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hr,ha]) (abs_nonneg _)
  exact (high.trans (abs_sub _ _)).not_gt (by linarith only [hi,hj])

/-- The failure set is contained in the least failing index and its
successor. The two-element covering set lives in ℕ to avoid wraparound. -/
theorem bad_grid {a b r : ℝ} (hk : 0 < k) (hr : 0 < r)
    (ha : 8 * (k : ℝ) * r ≤ |a|) :
    #{j : Fin (8*k) | |a * grid j + b| < r} ≤ 2 := by
  let S := univ.filter fun j : Fin (8*k) => |a * grid j + b| < r
  change S.card ≤ 2
  rcases S.eq_empty_or_nonempty with eq | ne
  · simp [eq]
  let i := S.min' ne
  have hi : i ∈ S := S.min'_mem ne
  apply le_trans _ (card_le_two (a := i.val) (b := i.val+1))
  apply card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
  intro j hj
  have low : i.val ≤ j.val := S.min'_le j hj
  have high := close hk hr ha (mem_filter.mp hi).2 (mem_filter.mp hj).2
  change j.val ∈ ({i.val, i.val+1} : Finset ℕ)
  simp only [mem_insert,mem_singleton]
  omega

#print axioms bad_grid

variable [Fintype I] [DecidableEq I]

/-- Conditional on the other coordinates the comparison is affine,
with the required slope. The intercept may vary freely on the fibers. -/
def Steep (k : ℕ) (r : ℝ) (F : (I → Fin (8*k)) → ℝ) : Prop :=
  ∃ i : I, ∀ rest : {j // j ≠ i} → Fin (8*k),
    ∃ a b : ℝ, 8 * (k : ℝ) * r ≤ |a| ∧
      ∀ t, F ((Equiv.funSplitAt i (Fin (8*k))).symm (t,rest)) = a * grid t + b

/-- Count bad rows of one comparison, keeping the other coordinates
fixed only for the duration of this comparison. -/
theorem Steep.count {r : ℝ} {F : (I → Fin (8*k)) → ℝ} (h : Steep k r F)
    (hk : 0 < k) (hr : 0 < r) :
    8*k * #{w | |F w| < r} ≤ 2 * Fintype.card (I → Fin (8*k)) := by
  obtain ⟨i,hi⟩ := h
  let e := Equiv.funSplitAt i (Fin (8*k))
  let B (w : I → Fin (8*k)) : ℕ := if |F w| < r then 1 else 0
  have count (rest : {j // j ≠ i} → Fin (8*k)) : ∑ t, B (e.symm (t,rest)) ≤ 2 := by
    obtain ⟨a,b,ha,eq⟩ := hi rest
    simpa only [B,e,eq,sum_boole,Nat.cast_id] using bad_grid hk hr ha
  have total : #{w | |F w| < r} = ∑ w, B w := by simp [B]
  rw [total,← Equiv.sum_comp e.symm B,Fintype.sum_prod_type_right,Fintype.card_congr e,
    Fintype.card_prod,Fintype.card_fin]
  have bound := sum_le_sum (s := univ) (fun rest _ => count rest)
  rw [sum_const,card_univ,smul_eq_mul] at bound
  exact (Nat.mul_le_mul_left _ bound).trans_eq (by ring)

#print axioms Steep.count

/-- Simultaneous gap on a station. The failure fraction is at most
`2*k / (8*k)`, so in particular at least half the grid succeeds. No
independence between the events for different vertices is assumed. -/
theorem avoid_station (P : Finset V) (small : P.card ≤ k) (hk : 0 < k)
    {r : ℝ} (hr : 0 < r) (F : V → (I → Fin (8*k)) → ℝ)
    (slopes : ∀ p ∈ P, Steep k r (F p)) :
    ∃ good : Finset (I → Fin (8*k)),
      3 * Fintype.card (I → Fin (8*k)) ≤ 4 * good.card ∧
      ∀ w ∈ good, ∀ p ∈ P, r ≤ |F p w| := by
  classical
  let B (p : V) := univ.filter fun w => |F p w| < r
  let bad := P.biUnion B
  let N := Fintype.card (I → Fin (8*k))
  have upper : 8*k * bad.card ≤ 2*k * N := by
    calc
      _ ≤ 8*k * ∑ p ∈ P, (B p).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ p ∈ P, 8*k * (B p).card := mul_sum ..
      _ ≤ ∑ _p ∈ P, 2*N := sum_le_sum fun p hp => (slopes p hp).count hk hr
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul]
        exact (Nat.mul_le_mul_right _ small).trans_eq (by ring)
  have four : 4 * bad.card ≤ N := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*k by omega)
    convert upper using 1
    ring
  refine ⟨univ \ bad, ?_, ?_⟩
  · have cover := card_sdiff_add_card_inter univ bad
    rw [univ_inter,card_univ] at cover
    unfold N at four
    omega
  · intro w hw p hp
    exact le_of_not_gt fun fail => (mem_sdiff.mp hw).2
      (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_univ _,fail⟩⟩)

/-- Average over the grid when each outgoing row is tested against
its own choice of station breakpoint. The cutoff endpoints have
deterministic margin. A gap transported to a nearby vertex may lose
`2ρ` before applying the frozen-threshold estimate. -/
theorem average_gap (P : Finset V) (small : P.card ≤ k) (hk : 0 < k)
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 ≤ ρ) (F : V → (I → Fin (8*k)) → ℝ)
    (slopes : ∀ p ∈ P, Steep k r (F p)) (N : ℕ)
    (D : (I → Fin (8*k)) → ℝ) (nn : ∀ w, 0 ≤ D w)
    (refresh : ∀ w, r ≤ 2 * N * D w + 2*ρ ∨
      ∃ p ∈ P, |F p w| ≤ 2 * N * D w + 2*ρ) :
    (Fintype.card (I → Fin (8*k)) : ℝ) * (r/2) ≤
      ∑ w, (2 * N * D w + 2*ρ) := by
  obtain ⟨good,size,avoid⟩ := avoid_station P small hk hr F slopes
  have half : (Fintype.card (I → Fin (8*k)) : ℝ) ≤ 2 * (good.card : ℝ) := by
    exact_mod_cast (show Fintype.card (I → Fin (8*k)) ≤ 2 * good.card by omega)
  calc
    _ ≤ ∑ _w ∈ good, r := by
      rw [sum_const,nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_right half hr.le]
    _ ≤ ∑ w ∈ good, (2 * N * D w + 2*ρ) := by
      apply sum_le_sum
      intro w hw
      rcases refresh w with h | ⟨p,hp,bound⟩
      · exact h
      · exact (avoid w hw p hp).trans bound
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ =>
      add_nonneg (mul_nonneg (by positivity) (nn w)) (by positivity)

/-- Average the frozen-threshold conclusion over both preparation and
fresh grid coefficients. The real level at `z` is compared with a
breakpoint of the station `P`. It suffices to have a large slope at
`x`, even if the reservation need not survive all the way to `x`.
For the launch estimate use `x = z`, `ρ = 0` and all preparations. -/
theorem average_refresh {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    (pos : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    (padded : Finset Ω) {π : ℝ} (mass : π ≤ ∑ i ∈ padded, p i)
    (P : Finset V) (small : P.card ≤ k) (hk : 0 < k) (x z : V)
    {r ρ M : ℝ} (hr : 0 < r) (hρ : 0 ≤ ρ)
    (F : Ω → (I → Fin (8*k)) → V → ℝ) (N : ℕ)
    (D : Ω → (I → Fin (8*k)) → ℝ) (nn : ∀ i w, 0 ≤ D i w)
    (slopes : ∀ i ∈ padded, ∀ v ∈ P, Steep k r (fun w => F i w x - F i w v))
    (ends : ∀ i w, r ≤ |F i w x - (-M)| ∧ r ≤ |F i w x - M|)
    (move : ∀ i w, |F i w x - F i w z| ≤ 2 * ρ)
    (refresh : ∀ i w, ∃ b ∈ insert (-M) (insert M (P.image (F i w))),
      |F i w z - b| ≤ 2 * N * D i w) :
    π * (r / 2) ≤ 2 * N * (∑ i, p i * ((∑ w, D i w) /
      (Fintype.card (I → Fin (8*k)) : ℝ))) + 2 * ρ := by
  let m : ℝ := Fintype.card (I → Fin (8*k))
  let avg (i : Ω) := (∑ w, D i w) / m
  have mpos : 0 < m := by
    have size : 0 < 8*k := by omega
    have : Nonempty (I → Fin (8*k)) := ⟨fun _ => ⟨0,size⟩⟩
    unfold m
    exact_mod_cast (Fintype.card_pos (α := I → Fin (8*k)))
  have localGap (i) (hi : i ∈ padded) : r / 2 ≤ 2 * N * avg i + 2*ρ := by
    have test (w) : r ≤ 2 * N * D i w + 2*ρ ∨
        ∃ v ∈ P, |F i w x - F i w v| ≤ 2 * N * D i w + 2*ρ := by
      obtain ⟨b,hb,hb'⟩ := refresh i w
      have near := (abs_sub_le (F i w x) (F i w z) b).trans (add_le_add (move i w) hb')
      rw [add_comm] at near
      rcases mem_insert.mp hb with rfl | hb
      · exact Or.inl ((ends i w).1.trans near)
      rcases mem_insert.mp hb with rfl | hb
      · exact Or.inl ((ends i w).2.trans near)
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
      exact Or.inr ⟨v,hv,near⟩
    have h := average_gap P small hk hr hρ (fun v w => F i w x - F i w v)
      (slopes i hi) N (D i) (nn i) test
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h
    apply le_of_mul_le_mul_left _ mpos
    unfold avg
    rw [mul_add,mul_left_comm m (2 * N),mul_div_cancel₀ _ mpos.ne']
    exact h

  calc
    _ ≤ (∑ i ∈ padded, p i) * (r/2) := mul_le_mul_of_nonneg_right mass (by positivity)
    _ ≤ ∑ i ∈ padded, p i * (2*N * avg i + 2*ρ) := by
      rw [sum_mul]
      exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (localGap i hi) (pos i)
    _ ≤ ∑ i, p i * (2*N * avg i + 2*ρ) := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro i _ _
      have havg : 0 ≤ avg i := div_nonneg (sum_nonneg fun w _ => nn i w) mpos.le
      exact mul_nonneg (pos i) (by positivity)
    _ = _ := by
      simp only [mul_add,mul_left_comm (p _) (2 * N : ℝ),sum_add_distrib,
        ← mul_sum,← sum_mul,total,one_mul]
      rfl

#print axioms avoid_station
#print axioms average_gap
#print axioms average_refresh
end GNRS.Assembly.Schedule
