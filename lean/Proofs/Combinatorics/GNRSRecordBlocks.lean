import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The pointwise record count for the change of lengths

This file proves the finite counting argument in §§3–4 of
`Research/GNRSChangingLengths.md`. A level `j` stands for the radius `2^j`.
Rescale lengths by one common power of two so that, for a nonempty list,
the smallest demand length is at least one. This translates all level
indices by the same integer and preserves each ratio of radii.
Levels may have gaps. The auxiliary tests kept at a level are an arbitrary
finite set, common to the point and the compared centers.

The input at a fixed position consists of weights, record probabilities
and a nearby selected demand at each positive level. The selection test
uses *all* levels in its open intermediate interval, even levels where
the weight of the position vanishes. Only the probability comparison
at the same level and auxiliary test is needed. The bound is uniform
over consecutive pieces of the list, including its initial segments.

`pointwise_record_bound` gives (7) with `C₁ = 3(4m + 64J + 2)`, where
`m` is the least natural number with `2M < 2^m`. We cut each block as
soon as its weight reaches `H/3`. The upper bound of one on each weight
keeps every block below `H/2`. The geometric construction of nearby
centers and the transfer of walk witnesses enter as hypotheses in
`Covered` and `Selected`.
-/

noncomputable section
namespace GNRS.RecordBlocks

open Finset

/-! ## Two dyadic bands -/

/-- The radius attached to a level. -/
def scale (j : ℕ) : ℝ := 2 ^ j

/-- The factor attached to an auxiliary test, equal to `2^(-n)`. -/
def decay (n : ℕ) : ℝ := (scale n)⁻¹

lemma scale_pos (j : ℕ) : 0 < scale j := by
  unfold scale
  positivity

lemma decay_pos (n : ℕ) : 0 < decay n := inv_pos.mpr (scale_pos n)

private lemma scale_mono : Monotone scale :=
  fun _ _ h => pow_le_pow_right₀ (by norm_num) h

private lemma decay_anti : Antitone decay :=
  fun i _ h => inv_anti₀ (scale_pos i) (scale_mono h)

private lemma scale_mul_decay (n : ℕ) : scale n * decay n = 1 :=
  mul_inv_cancel₀ (scale_pos n).ne'

private lemma shift_decay (r k : ℕ) : scale k * decay (r + k) = decay r := by
  have h : scale (r + k) = scale r * scale k := pow_add _ _ _
  rw [decay, h, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (scale_pos k).ne', one_mul]
  rfl

/-- The auxiliary test at a positive weight in §5 always exists before truncation. -/
theorem exists_bin {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    ∃ n : ℕ, decay (n + 1) < t ∧ t ≤ decay n := by
  simpa only [decay, scale, ← inv_pow] using
    exists_nat_pow_near_of_lt_one ht hu (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)

/-- The narrow band in the record sum `P_R^*`, intersected with retained tests. -/
def recordBand (T : Finset ℕ) (t : ℝ) : Finset ℕ :=
  T.filter fun n => (1 / 4) * decay n ≤ t ∧ t ≤ 2 * decay n

/-- The wider band `N(t)` from (5), intersected with retained tests. -/
def selectionBand (T : Finset ℕ) (t : ℝ) : Finset ℕ :=
  T.filter fun n => (1 / 8) * decay n ≤ t ∧ t ≤ 4 * decay n

/-- The width bound is strict because both endpoints of the band are included.
The least retained index in the band rules out every index `k` steps later. -/
private lemma band_card (T : Finset ℕ) (t a b : ℝ) (k : ℕ)
    (hb : 0 ≤ b) (gap : b < a * scale k) :
    (T.filter fun n => a * decay n ≤ t ∧ t ≤ b * decay n).card ≤ k := by
  let s := T.filter fun n => a * decay n ≤ t ∧ t ≤ b * decay n
  change s.card ≤ k
  rcases s.eq_empty_or_nonempty with hempty | hne
  · simp [hempty]
  let r := s.min' hne
  have low := (mem_filter.mp (show r ∈ s from s.min'_mem hne)).2.1
  have sub : s ⊆ Ico r (r + k) := by
    intro n hn
    refine mem_Ico.mpr ⟨s.min'_le n hn, ?_⟩
    by_contra! bad
    have sep := mul_lt_mul_of_pos_right gap (decay_pos (r + k))
    rw [mul_assoc, shift_decay] at sep
    exact sep.not_ge (low.trans (((mem_filter.mp hn).2.2).trans
      (mul_le_mul_of_nonneg_left (decay_anti bad) hb)))
  simpa only [Nat.card_Ico, Nat.add_sub_cancel_left] using card_le_card sub

/-- At most four terms contribute to a record probability. -/
theorem recordBand_card (T : Finset ℕ) (t : ℝ) : (recordBand T t).card ≤ 4 :=
  band_card T t _ _ _ (by norm_num) (by norm_num [scale])

/-- At most six terms contribute to a center's selection sum at a level. -/
theorem selectionBand_card (T : Finset ℕ) (t : ℝ) : (selectionBand T t).card ≤ 6 :=
  band_card T t _ _ _ (by norm_num) (by norm_num [scale])

/-- Comparing weights within a factor of two transfers every retained index. -/
theorem band_subset (T : Finset ℕ) {t y : ℝ} (low : t ≤ 2 * y) (high : y ≤ 2 * t) :
    recordBand T t ⊆ selectionBand T y := by
  intro n hn
  obtain ⟨hnT, h₁, h₂⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hnT, by linarith only [low, h₁], by linarith only [high, h₂]⟩

/-! ## Summing errors over sparse levels -/

/-- A geometric series on any finite list beginning at or above level `r`.
After removing the least term's index, all remaining indices have increased
by at least one, which halves the inductive bound. -/
theorem dyadic_sum (s : Finset ℕ) (r : ℕ) (lower : ∀ j ∈ s, r ≤ j) :
    ∑ j ∈ s, decay j ≤ 2 * decay r := by
  induction s using Finset.induction_on_min generalizing r with
  | empty =>
    rw [sum_empty]
    exact mul_nonneg (by norm_num) (decay_pos r).le
  | insert a s above ih =>
    have ha : a ∉ s := fun h => (above a h).false
    rw [sum_insert ha]
    have tail := ih (a + 1) above
    have half : 2 * decay (a + 1) = decay a := by
      simpa [scale] using shift_decay a 1
    rw [half] at tail
    linarith only [tail, decay_anti (lower a (mem_insert_self _ _))]

/-- A cost bounded levelwise by `c` times the ratio of the bottom radius
to the current radius has total at most `2*c`. -/
private lemma ratio_sum (s : Finset ℕ) (r : ℕ) (lower : ∀ j ∈ s, r ≤ j)
    (c : ℝ) (hc : 0 ≤ c) :
    ∑ j ∈ s, c * scale r * decay j ≤ 2 * c := by
  rw [← mul_sum]
  calc
    _ ≤ c * scale r * (2 * decay r) :=
      mul_le_mul_of_nonneg_left (dyadic_sum s r lower) (mul_nonneg hc (scale_pos r).le)
    _ = 2 * c * (scale r * decay r) := by ring
    _ = 2 * c := by rw [scale_mul_decay, mul_one]

/-! ## From one block to the whole list -/

/-- A consecutive sublist of `S`. Gaps in the original list are harmless. -/
structure Consecutive (S B : Finset ℕ) : Prop where
  subset : B ⊆ S
  between : ∀ {r i j}, r ∈ B → j ∈ B → i ∈ S → r ≤ i → i ≤ j → i ∈ B

variable {S B : Finset ℕ}

/-- The entire list is allowed, even if empty. -/
theorem consecutive_self (S : Finset ℕ) : Consecutive S S :=
  ⟨Subset.rfl, fun _ _ h _ _ => h⟩

/-- Cutting a consecutive piece by an interval preserves consecutiveness. -/
private lemma Consecutive.cut (piece : Consecutive S B) (p : ℕ → Prop)
    [DecidablePred p] (closed : ∀ {r i j}, p r → p j → r ≤ i → i ≤ j → p i) :
    Consecutive S (B.filter p) := by
  refine ⟨(filter_subset _ _).trans piece.subset, ?_⟩
  intro r i j hr hj hi hri hij
  obtain ⟨hrB, hrp⟩ := mem_filter.mp hr
  obtain ⟨hjB, hjp⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨piece.between hrB hjB hi hri hij, closed hrp hjp hri hij⟩

/-- In particular the same result will apply up to any cutoff. -/
theorem Consecutive.initial (piece : Consecutive S B) (u : ℕ) :
    Consecutive S (B.filter fun i => i ≤ u) :=
  piece.cut _ fun _ hj _ hij => hij.trans hj

/-- The first prefix reaching `T` has weight at most `T+1`. We only need
existence, so we remove the largest index until it is needed to cross `T`. -/
private lemma prefix_weight (B : Finset ℕ) (w : ℕ → ℝ) {T : ℝ}
    (hT : 0 < T) (upper : ∀ j ∈ B, w j ≤ 1) (large : T ≤ ∑ j ∈ B, w j) :
    ∃ u ∈ B, T ≤ ∑ j ∈ B with j ≤ u, w j ∧ (∑ j ∈ B with j ≤ u, w j) ≤ T + 1 := by
  induction B using Finset.induction_on_max with
  | empty =>
    rw [sum_empty] at large
    exact (hT.not_ge large).elim
  | insert a B below ih =>
    by_cases reach : T ≤ ∑ j ∈ B, w j
    · obtain ⟨u, hu, bounds⟩ := ih (fun j hj => upper j (mem_insert_of_mem hj)) reach
      refine ⟨u, mem_insert_of_mem hu, ?_⟩
      rw [filter_insert, ite_eq_right (below u hu).not_ge]
      exact bounds
    · have ha : a ∉ B := fun h => (below a h).false
      have all : ∀ j ∈ insert a B, j ≤ a := by
        intro j hj
        rcases mem_insert.mp hj with rfl | h
        · exact le_rfl
        exact (below j h).le
      refine ⟨a, mem_insert_self _ _, ?_⟩
      rw [filter_true_of_mem all]
      refine ⟨large, ?_⟩
      rw [sum_insert ha]
      linarith only [lt_of_not_ge reach, upper a (mem_insert_self _ _)]

/-- Sum the estimates for consecutive pieces of weight at most `H/2`.
We cut as soon as the weight reaches `H/3`, so every piece except possibly
the last has weight at least `H/3`. The additive one in the conclusion
accounts for that final piece. No bound on the number of levels is used. -/
theorem sum_of_block_bound (piece : Consecutive S B) (w q : ℕ → ℝ)
    {H C : ℝ} (hH : 6 ≤ H) (hC : 0 ≤ C)
    (weights : ∀ j ∈ S, 0 ≤ w j ∧ w j ≤ 1)
    (cap : ∀ U, Consecutive S U → (∑ j ∈ U, w j) ≤ H / 2 → (∑ j ∈ U, q j) ≤ C) :
    (∑ j ∈ B, q j) ≤ C * (1 + 3 * (∑ j ∈ B, w j) / H) := by
  have pos : 0 < H := by linarith
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases large : H / 3 ≤ ∑ j ∈ B, w j
    · obtain ⟨u, hu, lo, hi⟩ := prefix_weight B w (by positivity : 0 < H / 3)
        (fun j hj => (weights j (piece.subset hj)).2) large
      have first := cap _ (piece.initial u) (by linarith only [hi, hH])
      have rest := piece.cut (fun i => ¬ i ≤ u) fun hr _ hri _ hi => hr (hri.trans hi)
      have strict : (B.filter fun i => ¬ i ≤ u) ⊂ B :=
        filter_ssubset.mpr ⟨u, hu, fun h => h le_rfl⟩
      have pay : 1 ≤ 3 * (∑ j ∈ B with j ≤ u, w j) / H :=
        (le_div_iff₀ pos).mpr (by linarith only [lo])
      rw [← sum_filter_add_sum_filter_not B (fun j => j ≤ u) q,
        ← sum_filter_add_sum_filter_not B (fun j => j ≤ u) w]
      refine (add_le_add (first.trans (le_mul_of_one_le_right hC pay))
        (ih _ strict rest)).trans_eq ?_
      ring
    · have small := cap B piece (by linarith only [lt_of_not_ge large, hH])
      have total : 0 ≤ ∑ j ∈ B, w j := sum_nonneg fun j hj =>
        (weights j (piece.subset hj)).1
      exact small.trans (le_mul_of_one_le_right hC (le_add_of_nonneg_right (by positivity)))

/-! ## The data at one position and at a selected demand -/

/-- Values at a single position of a walk. The position may carry different
record probabilities on different visits to the same metric point. -/
structure Data where
  /-- All dyadic levels, without repetitions. -/
  levels : Finset ℕ
  /-- Retained auxiliary tests at each level. -/
  tests : ℕ → Finset ℕ
  /-- The weight `ψ_R(z)`. -/
  weight : ℕ → ℝ
  /-- The probability `P_{R,n}(z)`. -/
  record : ℕ → ℕ → ℝ
  /-- Radius threshold in (4). -/
  M : ℝ
  /-- Weighted radius threshold in (4). -/
  J : ℝ
  /-- Intermediate sum threshold `H_*` in (4). -/
  H : ℝ

/-- Values at a selected center. The demand index is implicit, so that
coincident centers of different demand lengths can be treated separately. -/
structure Mark where
  /-- The distance between the two endpoints of the demand. -/
  length : ℝ
  /-- The values `ψ_R(x_k)` at the first endpoint. -/
  weight : ℕ → ℝ
  /-- The local test probabilities `p_{R,n,k}` at the first endpoint. -/
  success : ℕ → ℕ → ℝ

/-- Contribution of one radius on the left of (7), zero at zero weight. -/
def Data.charge (D : Data) (j : ℕ) : ℝ :=
  D.weight j * ∑ n ∈ recordBand (D.tests j) (D.weight j), D.record j n

/-- The term for one available level on the left of (5). -/
def Mark.payment (x : Mark) (D : Data) (j : ℕ) : ℝ :=
  x.weight j * ∑ n ∈ selectionBand (D.tests j) (x.weight j), x.success j n

/-- Exactly (4). Strict comparisons are used at both ends of the
intermediate sum. Since the radii are strictly increasing, a smaller
radius than `2^j` is equivalently a level `i < j`. -/
def Mark.available (x : Mark) (D : Data) : Finset ℕ :=
  D.levels.filter fun j =>
    D.M * x.length < scale j ∧ D.J * x.length ≤ x.weight j * scale j ∧
      (∑ i ∈ D.levels with D.M * x.length < scale i ∧ i < j, x.weight i) ≤ D.H

/-- Bounds used by the counting argument, implied by §1 and by clipping
the weights and taking probabilities. -/
structure Bounds (D : Data) : Prop where
  M : 1 ≤ D.M
  J : 1 ≤ D.J
  H : 100 ≤ D.H
  weights : ∀ j ∈ D.levels, 0 ≤ D.weight j ∧ D.weight j ≤ 1
  records : ∀ j ∈ D.levels, ∀ n ∈ D.tests j, D.record j n ≤ 1

/-- The precise input from the selected demand at the bottom of a block.
The probability comparison has no index-band or availability premise.
It only needs a large radius and a long enough probe at the *same* test.
Neither probabilities nor witnesses are transported between levels. -/
structure Selected (D : Data) (r : ℕ) (x : Mark) : Prop where
  /-- The demand's level is `r`. -/
  low : scale r ≤ x.length
  high : x.length < 2 * scale r
  /-- Nonnegativity permits restricting the sum in (5) to part of the list. -/
  weights : ∀ j ∈ D.levels, 0 ≤ x.weight j
  tests : ∀ j ∈ D.levels, ∀ n ∈ D.tests j, 0 ≤ x.success j n
  /-- Strict selection inequality (5). -/
  chosen : (∑ j ∈ x.available D, x.payment D j) < 1
  /-- Moving to a center at distance at most `2*b*2^r` costs this much
  by the Lipschitz bound of the weight. -/
  variation : ∀ j ∈ D.levels, r ≤ j →
    |D.weight j - x.weight j| * scale j ≤ 2 * scale r
  /-- A padded record witness can be extended to the nearby center. -/
  transfer : ∀ j ∈ D.levels, ∀ n ∈ D.tests j,
    D.M * x.length < scale j → 2 * D.J * x.length ≤ decay n * scale j →
    D.record j n ≤ x.success j n

variable {D : Data} {x : Mark} {r j : ℕ}

private lemma Selected.length_pos (sel : Selected D r x) : 0 < x.length :=
  (scale_pos r).trans_le sel.low

/-- The crude estimate used for the two kinds of discarded levels. -/
private lemma Bounds.charge_le (bd : Bounds D) (hj : j ∈ D.levels) :
    D.charge j ≤ 4 * D.weight j := by
  have count := recordBand_card (D.tests j) (D.weight j)
  have sum := sum_le_card_nsmul (recordBand (D.tests j) (D.weight j))
    (D.record j) 1 (fun n hn => bd.records j hj n (mem_filter.mp hn).1)
  rw [nsmul_eq_mul, mul_one] at sum
  have four : ((recordBand (D.tests j) (D.weight j)).card : ℝ) ≤ 4 := by
    exact_mod_cast count
  unfold Data.charge
  rw [mul_comm 4]
  exact mul_le_mul_of_nonneg_left (sum.trans four) (bd.weights j hj).1

private lemma Selected.payment_nonneg (sel : Selected D r x) (hj : j ∈ D.levels) :
    0 ≤ x.payment D j :=
  mul_nonneg (sel.weights j hj)
    (sum_nonneg fun n hn => sel.tests j hj n (mem_filter.mp hn).1)

/-- Over the entire block, replacing the position by its bottom center
increases the weight sum by at most four. This includes intermediate
levels where the position itself has weight zero. -/
private lemma Selected.weight_sum (sel : Selected D r x)
    (sub : B ⊆ D.levels) (lower : ∀ i ∈ B, r ≤ i) :
    (∑ i ∈ B, x.weight i) ≤ (∑ i ∈ B, D.weight i) + 4 := by
  calc
    _ ≤ ∑ i ∈ B, (D.weight i + 2 * scale r * decay i) := by
      refine sum_le_sum fun i hi => ?_
      have localBound : |D.weight i - x.weight i| ≤ 2 * scale r * decay i := by
        rw [decay, ← div_eq_mul_inv]
        exact (le_div_iff₀ (scale_pos i)).mpr (sel.variation i (sub hi) (lower i hi))
      linarith only [(abs_sub_le_iff.mp localBound).2]
    _ ≤ _ := by
      rw [sum_add_distrib]
      linarith only [ratio_sum B r lower 2 (by norm_num)]

/-- The middle interval in (4) is contained in the current block. Its lower
endpoint is at least the bottom radius and the upper endpoint is in the block.
This is where consecutiveness matters. -/
private lemma Selected.intermediate (sel : Selected D r x) (bd : Bounds D)
    (piece : Consecutive D.levels B) (hr : r ∈ B) (lower : ∀ i ∈ B, r ≤ i)
    (small : (∑ i ∈ B, D.weight i) ≤ D.H / 2) (hj : j ∈ B) :
    (∑ i ∈ D.levels with D.M * x.length < scale i ∧ i < j, x.weight i) ≤ D.H := by
  have sub : (D.levels.filter fun i => D.M * x.length < scale i ∧ i < j) ⊆ B := by
    intro i hi
    obtain ⟨hiS, lo, hi⟩ := mem_filter.mp hi
    have start := sel.low.trans (le_mul_of_one_le_left sel.length_pos.le bd.M)
    have hri : r ≤ i := le_of_not_gt fun lt => lo.not_ge ((scale_mono lt.le).trans start)
    exact piece.between hr hj hiS hri hi.le
  refine (sum_le_sum_of_subset_of_nonneg sub
    (fun i hi _ => sel.weights i (piece.subset hi))).trans ?_
  linarith only [sel.weight_sum piece.subset lower, small, bd.H]


/-! ## Paying for levels in one block -/

/-- At a level surviving both discards, the center passes the weighted
radius test in (4) and can pay for every record index at this level.
The factor two comes from comparing the point and center weights. -/
private lemma Selected.surviving (sel : Selected D r x) (bd : Bounds D)
    (hj : j ∈ D.levels) (hrj : r ≤ j)
    (far : D.M * x.length < scale j)
    (enough : 4 * D.J * x.length ≤ D.weight j * scale j) :
    D.J * x.length ≤ x.weight j * scale j ∧ D.charge j ≤ 2 * x.payment D j := by
  -- In units of radius, the variation is at most half the point weight.
  have shift := sel.variation j hj hrj
  rw [← abs_of_pos (scale_pos j), ← abs_mul, sub_mul] at shift
  have base := sel.low.trans (le_mul_of_one_le_left sel.length_pos.le bd.J)
  obtain ⟨down, up⟩ := abs_le.mp shift
  have low : D.weight j ≤ 2 * x.weight j := by
    apply (mul_le_mul_iff_left₀ (scale_pos j)).mp
    linarith only [up, base, enough]
  have high : x.weight j ≤ 2 * D.weight j := by
    apply (mul_le_mul_iff_left₀ (scale_pos j)).mp
    linarith only [down, base, enough, scale_pos r]
  refine ⟨by linarith only [up, base, enough, scale_pos r], ?_⟩
  -- Every record index gives a sufficiently long probe for transfer.
  let A := recordBand (D.tests j) (D.weight j)
  let C := selectionBand (D.tests j) (x.weight j)
  have compare : (∑ n ∈ A, D.record j n) ≤ ∑ n ∈ C, x.success j n := by
    calc
      _ ≤ ∑ n ∈ A, x.success j n := by
        refine sum_le_sum fun n hn => ?_
        obtain ⟨ht, _, decayBound⟩ := mem_filter.mp hn
        apply sel.transfer j hj n ht far
        linarith only [enough, mul_le_mul_of_nonneg_right decayBound (scale_pos j).le]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (band_subset _ low high)
        fun n hn _ => sel.tests j hj n (mem_filter.mp hn).1
  have nonneg : 0 ≤ ∑ n ∈ C, x.success j n :=
    sum_nonneg fun n hn => sel.tests j hj n (mem_filter.mp hn).1
  unfold Data.charge Mark.payment
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left compare (bd.weights j hj).1).trans
    (mul_le_mul_of_nonneg_right low nonneg)

/-- The first exponent with `2M < 2^m`. Using this whole number in place
of a real logarithm keeps the cost of the initial discard logarithmic in `M`. -/
def cutoff (M : ℝ) : ℕ :=
  Nat.find (pow_unbounded_of_one_lt (2 * M) (by norm_num : (1 : ℝ) < 2))

/-- The first discard consists of the levels up to and including `M d_k`.
Only the initial `cutoff M` levels starting at `r` can contribute. -/
private lemma Selected.near (sel : Selected D r x) (bd : Bounds D)
    (sub : B ⊆ D.levels) (lower : ∀ i ∈ B, r ≤ i)
    (short : ∀ j ∈ B, scale j ≤ D.M * x.length) :
    (∑ j ∈ B, D.charge j) ≤ 4 * (cutoff D.M : ℝ) := by
  have radius : 2 * D.M < scale (cutoff D.M) :=
    Nat.find_spec (pow_unbounded_of_one_lt (2 * D.M) (by norm_num : (1 : ℝ) < 2))
  have length : D.M * x.length < scale (r + cutoff D.M) := by
    calc
      _ < D.M * (2 * scale r) := mul_lt_mul_of_pos_left sel.high (by linarith only [bd.M])
      _ = scale r * (2 * D.M) := by ring
      _ < scale r * scale (cutoff D.M) := mul_lt_mul_of_pos_left radius (scale_pos r)
      _ = _ := (pow_add (2 : ℝ) r (cutoff D.M)).symm
  have cover : B ⊆ Ico r (r + cutoff D.M) := by
    intro j hj
    exact mem_Ico.mpr ⟨lower j hj, lt_of_not_ge fun ge =>
      length.not_ge ((scale_mono ge).trans (short j hj))⟩
  have count : (B.card : ℝ) ≤ cutoff D.M := by
    have h := card_le_card cover
    rw [Nat.card_Ico, Nat.add_sub_cancel_left] at h
    exact_mod_cast h
  calc
    _ ≤ ∑ _j ∈ B, (4 : ℝ) := by
      refine sum_le_sum fun j hj => ?_
      linarith only [bd.charge_le (sub hj), (bd.weights j (sub hj)).2]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      linarith only [count]

/-- The second discard is controlled by a geometric series. If
`ψ_R(z) R < 4J d_k`, its charge is at most `32J · 2^r / R`. -/
private lemma Selected.light (sel : Selected D r x) (bd : Bounds D)
    (sub : B ⊆ D.levels) (lower : ∀ i ∈ B, r ≤ i)
    (tiny : ∀ j ∈ B, D.weight j * scale j < 4 * D.J * x.length) :
    (∑ j ∈ B, D.charge j) ≤ 64 * D.J := by
  have pos : 0 ≤ D.J := by linarith only [bd.J]
  calc
    _ ≤ ∑ j ∈ B, 32 * D.J * scale r * decay j := by
      refine sum_le_sum fun j hj => ?_
      rw [decay, ← div_eq_mul_inv]
      apply (le_div_iff₀ (scale_pos j)).mpr
      have cost := mul_le_mul_of_nonneg_right (bd.charge_le (sub hj)) (scale_pos j).le
      linarith only [cost, tiny j hj, mul_le_mul_of_nonneg_left sel.high.le pos]
    _ ≤ _ := by linarith only [ratio_sum B r lower (32 * D.J) (by positivity)]

/-- Surviving levels use distinct summands of the *same* center's
selection test. All omitted terms in that test are nonnegative. -/
private lemma Selected.paid (sel : Selected D r x) (bd : Bounds D)
    (piece : Consecutive D.levels B) (hr : r ∈ B) (lower : ∀ i ∈ B, r ≤ i)
    (small : (∑ i ∈ B, D.weight i) ≤ D.H / 2)
    (U : Finset ℕ) (sub : U ⊆ B)
    (far : ∀ j ∈ U, D.M * x.length < scale j)
    (enough : ∀ j ∈ U, 4 * D.J * x.length ≤ D.weight j * scale j) :
    (∑ j ∈ U, D.charge j) ≤ 2 := by
  have survive (j : ℕ) (hj : j ∈ U) :=
    sel.surviving bd (piece.subset (sub hj)) (lower j (sub hj)) (far j hj) (enough j hj)
  have available : U ⊆ x.available D := by
    intro j hj
    exact mem_filter.mpr ⟨piece.subset (sub hj), far j hj, (survive j hj).1,
      sel.intermediate bd piece hr lower small (sub hj)⟩
  have budget : (∑ j ∈ U, x.payment D j) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg available
      (fun _ hj _ => sel.payment_nonneg (mem_filter.mp hj).1)).trans sel.chosen.le
  calc
    _ ≤ ∑ j ∈ U, 2 * x.payment D j := sum_le_sum fun j hj => (survive j hj).2
    _ ≤ 2 := by
      rw [← mul_sum]
      linarith only [budget]

/-- The two discarded classes and the charge paid by the selection test.
Only the fixed parameters `M` and `J` occur here. -/
def blockCost (M J : ℝ) : ℝ := 4 * (cutoff M : ℝ) + 64 * J + 2

private lemma Bounds.cost_nonneg (bd : Bounds D) : 0 ≤ blockCost D.M D.J := by
  have pos : 0 ≤ D.J := by linarith only [bd.J]
  unfold blockCost
  positivity

/-- A block with its first positive level at the bottom. First remove
small radii, then remove low weights among the remaining levels. -/
private lemma Selected.block (sel : Selected D r x) (bd : Bounds D)
    (piece : Consecutive D.levels B) (hr : r ∈ B) (lower : ∀ i ∈ B, r ≤ i)
    (small : (∑ i ∈ B, D.weight i) ≤ D.H / 2) :
    (∑ j ∈ B, D.charge j) ≤ blockCost D.M D.J := by
  let near := fun j => scale j ≤ D.M * x.length
  let light := fun j => D.weight j * scale j < 4 * D.J * x.length
  let F := B.filter fun j => ¬ near j
  have subF : F ⊆ B := filter_subset _ _
  have subU : (F.filter fun j => ¬ light j) ⊆ F := filter_subset _ _
  have first := sel.near bd ((filter_subset near B).trans piece.subset)
    (fun i hi => lower i (mem_filter.mp hi).1) (fun _ hj => (mem_filter.mp hj).2)
  have second := sel.light bd ((filter_subset light F).trans (subF.trans piece.subset))
    (fun i hi => lower i (subF (mem_filter.mp hi).1)) (fun _ hj => (mem_filter.mp hj).2)
  have last := sel.paid bd piece hr lower small _ (subU.trans subF)
    (fun _ hj => lt_of_not_ge (mem_filter.mp (subU hj)).2)
    (fun _ hj => le_of_not_gt (mem_filter.mp hj).2)
  rw [← sum_filter_add_sum_filter_not B near D.charge,
    ← sum_filter_add_sum_filter_not F light D.charge]
  unfold blockCost
  rw [add_assoc]
  exact add_le_add first (add_le_add second last)

/-! ## The pointwise estimate -/

/-- A nonzero summand must come from a strictly positive weight. This
needs no lower bound on the input record probabilities. -/
private lemma Bounds.positive (bd : Bounds D) (hj : j ∈ D.levels)
    (hne : D.charge j ≠ 0) : 0 < D.weight j := by
  refine lt_of_le_of_ne (bd.weights j hj).1 fun h => hne ?_
  rw [Data.charge, ← h, zero_mul]

/-- Each positive weight has a nearby selected demand. The given
estimates for it are precisely the non-combinatorial inputs to the count. -/
def Covered (D : Data) : Prop :=
  ∀ r ∈ D.levels, 0 < D.weight r → ∃ x, Selected D r x

/-- Bound an arbitrary consecutive block of total weight at most `H/2`.
Trim only the leading zero weights. Keeping the internal zeros is essential
because the center may have positive weight there in test (4). -/
theorem block_bound (bd : Bounds D) (marks : Covered D)
    (piece : Consecutive D.levels B) (small : (∑ i ∈ B, D.weight i) ≤ D.H / 2) :
    (∑ j ∈ B, D.charge j) ≤ blockCost D.M D.J := by
  let P := B.filter fun j => 0 < D.weight j
  rcases P.eq_empty_or_nonempty with empty | nonempty
  · have zero : ∑ j ∈ B, D.charge j = 0 := by
      refine sum_eq_zero fun j hj => by_contra fun hne => ?_
      have mem : j ∈ P := mem_filter.mpr ⟨hj, bd.positive (piece.subset hj) hne⟩
      rw [empty] at mem
      exact notMem_empty _ mem
    rw [zero]
    exact bd.cost_nonneg
  let r := P.min' nonempty
  obtain ⟨hr, pos⟩ := mem_filter.mp (show r ∈ P from P.min'_mem nonempty)
  obtain ⟨x, sel⟩ := marks r (piece.subset hr) pos
  have tailPiece := piece.cut (fun i => r ≤ i) fun lo _ le _ => lo.trans le
  have tailSmall : (∑ i ∈ B with r ≤ i, D.weight i) ≤ D.H / 2 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i hi _ => (bd.weights i (piece.subset hi)).1)).trans small
  have trim : (∑ j ∈ B with r ≤ j, D.charge j) = ∑ j ∈ B, D.charge j :=
    sum_filter_of_ne fun j hj hne =>
      P.min'_le j (mem_filter.mpr ⟨hj, bd.positive (piece.subset hj) hne⟩)
  rw [← trim]
  exact sel.block bd tailPiece (mem_filter.mpr ⟨hr, le_rfl⟩)
    (fun i hi => (mem_filter.mp hi).2) tailSmall

/-- Equation (7) for any consecutive range of levels, with an explicit
constant independent of `H ≥ 100`. Use `consecutive_self` for the whole list
and `Consecutive.initial` for any prefix. The tests and availability sets
always refer to the full data, even for a prefix. -/
theorem pointwise_record_bound (bd : Bounds D) (marks : Covered D)
    (piece : Consecutive D.levels B) :
    (∑ j ∈ B with 0 < D.weight j, D.charge j) ≤
      3 * blockCost D.M D.J * (1 + (1 / D.H) * ∑ j ∈ B, D.weight j) := by
  rw [sum_filter_of_ne (fun j hj hne => bd.positive (piece.subset hj) hne)]
  have total := sum_of_block_bound piece D.weight D.charge (by linarith only [bd.H])
    bd.cost_nonneg bd.weights (fun _ => block_bound bd marks)
  refine total.trans ?_
  rw [div_eq_mul_inv, one_div]
  linarith only [bd.cost_nonneg]

#print axioms scale_pos
#print axioms decay_pos
#print axioms exists_bin
#print axioms recordBand_card
#print axioms selectionBand_card
#print axioms band_subset
#print axioms dyadic_sum
#print axioms consecutive_self
#print axioms Consecutive.initial
#print axioms sum_of_block_bound
#print axioms block_bound
#print axioms pointwise_record_bound

end GNRS.RecordBlocks
