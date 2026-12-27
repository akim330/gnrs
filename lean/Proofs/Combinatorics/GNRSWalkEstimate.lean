import Proofs.Combinatorics.GNRSAffineEnergy
import Proofs.Combinatorics.GNRSRecordBlocks
import Proofs.Combinatorics.GNRSWindowAverage
import Proofs.Combinatorics.GNRSBadWindows

/-!
# Integrating the record count along one walk

We prove the estimate (13) of §5 of `Research/GNRSChangingLengths.md`.
At a good center, charge the **single** auxiliary index n used to find its
records. The radius is fixed for this pair of indices. Fubini can be applied
before summing because the receiving positions have the same index in the
slightly wider band used in (7).

The local data consist of the two contractions along the walk and measurable
weights and record probabilities satisfying the mark and window conditions.
The theorem makes no independence assumption between windows.

As in GNRSRecordBlocks, rescale once so the smallest demand is at least one.
Retain all n ≤ j at radius 2^j, using a common finite superset for simplicity.
Omitted indices at level j then cost at most 2^(-j) per unit length, even
without a lower bound on the smallest positive cutoff value.
-/

noncomputable section

namespace GNRS.Windows

open Finset MeasureTheory GNRS.RecordBlocks GNRS.AffineEnergy

/-- The unit-density measure of a closed interval, expressed as a function. -/
private def box (a b : ℝ) : ℝ → ℝ := (Set.Icc a b).indicator 1

private lemma box_nonneg (a b t : ℝ) : 0 ≤ box a b t :=
  Set.indicator_nonneg (fun _ _ => show (0 : ℝ) ≤ 1 by norm_num) t

private lemma box_one {a b t : ℝ} (ht : t ∈ Set.Icc a b) : box a b t = 1 :=
  Set.indicator_of_mem ht _

private lemma box_int (a b : ℝ) : Integrable (box a b) := by
  apply (integrable_indicator_iff measurableSet_Icc).mpr
  exact integrableOn_const isCompact_Icc.measure_ne_top

private lemma box_mass {a b : ℝ} (h : a ≤ b) : (∫ t, box a b t) = b - a := by
  unfold box
  rw [integral_indicator_one measurableSet_Icc, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr h)]

/-- The total radius of any sparse collection through a fixed level. -/
theorem scale_sum (S : Finset ℕ) (R : ℝ) (hR : 0 ≤ R)
    (hs : ∀ j ∈ S, scale j ≤ R) : ∑ j ∈ S, scale j ≤ 2 * R := by
  induction S using Finset.induction_on_max generalizing R with
  | empty => simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hR
  | insert m S below ih =>
    have hm : m ∉ S := fun h => (below m h).false
    have hm' := hs m (mem_insert_self m S)
    have sub : ∀ j ∈ S, scale j ≤ scale m / 2 := by
      intro j hj
      have h : (2 : ℝ) ^ (j+1) ≤ 2 ^ m :=
        pow_le_pow_right₀ (by norm_num) (below j hj)
      rw [pow_succ] at h
      exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr h
    rw [sum_insert hm]
    linarith only [hm', ih _ (half_pos (scale_pos m)).le sub]

/-- Each column j has a weight, and each retained test n has a record
probability. Position is the last argument of each function. The weights
are extended by zero off the arclength interval. The probabilities there
can, for example, be zero. The bounds apply even at the endpoints. -/
structure Table where
  L : ℝ
  length_nonneg : 0 ≤ L
  levels : Finset ℕ
  tests : Finset ℕ
  retained : ∀ j ∈ levels, ∀ n ≤ j, n ∈ tests
  M : ℝ
  J : ℝ
  H : ℝ
  M_ge : 1 ≤ M
  J_ge : 1 ≤ J
  H_ge : 100 ≤ H
  w : ℕ → ℝ → ℝ
  p : ℕ → ℕ → ℝ → ℝ
  w_meas : ∀ j ∈ levels, Measurable (w j)
  p_meas : ∀ j ∈ levels, ∀ n ∈ tests, Measurable (p j n)
  weight : ∀ j ∈ levels, ∀ t, 0 ≤ w j t ∧ w j t ≤ 1
  zero : ∀ j ∈ levels, ∀ t ∉ Set.Icc 0 L, w j t = 0
  prob : ∀ j ∈ levels, ∀ n ∈ tests, ∀ t, 0 ≤ p j n t ∧ p j n t ≤ 1

namespace Table

variable (T : Table) {j n : ℕ} {B : Finset ℕ}

/-- View one position as data for the finite block theorem. -/
def atTime (t : ℝ) : Data where
  levels := T.levels
  tests := fun _ => T.tests
  weight := fun i => T.w i t
  record := fun i k => T.p i k t
  M := T.M
  J := T.J
  H := T.H

/-- The charge received for a single test. The band is checked at the
receiving point, even if the center was in a narrower range of weights. -/
def receive (j n : ℕ) (s : ℝ) : ℝ :=
  if (1 / 4) * decay n ≤ T.w j s ∧ T.w j s ≤ 2 * decay n then
    T.w j s * T.p j n s else 0

private lemma weight_box (hj : j ∈ T.levels) (s : ℝ) : T.w j s ≤ box 0 T.L s := by
  by_cases h : s ∈ Set.Icc 0 T.L
  · rw [box_one h]
    exact (T.weight j hj s).2
  rw [T.zero j hj s h]
  exact box_nonneg _ _ _

lemma weight_int (hj : j ∈ T.levels) : Integrable (T.w j) := by
  apply (box_int 0 T.L).mono' (T.w_meas j hj).aestronglyMeasurable
  refine ae_of_all _ fun s => ?_
  rw [Real.norm_of_nonneg (T.weight j hj s).1]
  exact T.weight_box hj s

lemma receive_nonneg (hj : j ∈ T.levels) (hn : n ∈ T.tests) (s : ℝ) :
    0 ≤ T.receive j n s := by
  unfold receive
  split
  · exact mul_nonneg (T.weight j hj s).1 (T.prob j hj n hn s).1
  · exact le_rfl

lemma receive_int (hj : j ∈ T.levels) (hn : n ∈ T.tests) :
    Integrable (T.receive j n) := by
  have hw := T.w_meas j hj
  have h : Measurable (T.receive j n) := by
    unfold receive
    apply Measurable.ite _ (hw.mul (T.p_meas j hj n hn)) measurable_const
    exact (measurableSet_le measurable_const hw).inter (measurableSet_le hw measurable_const)
  apply (T.weight_int hj).mono' h.aestronglyMeasurable
  refine ae_of_all _ fun s => ?_
  rw [Real.norm_of_nonneg (T.receive_nonneg hj hn s)]
  unfold receive
  split
  · exact mul_le_of_le_one_right (T.weight j hj s).1 (T.prob j hj n hn s).2
  · exact (T.weight j hj s).1

private lemma receive_eq (j : ℕ) (t : ℝ) :
    (∑ n ∈ T.tests, T.receive j n t) = (T.atTime t).charge j := by
  unfold Data.charge atTime recordBand
  dsimp
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  simp only [receive, mul_ite, mul_zero]

/-- This is precisely the hypothesis that the selection inequality,
nearby mark and same-test transfer of §4 hold at each position. -/
def HasMarks : Prop := ∀ t ∈ Set.Icc 0 T.L, Covered (T.atTime t)

/-- Coefficient in the pointwise record bound. -/
def cap : ℝ := 3 * blockCost T.M T.J

lemma cap_nonneg : 0 ≤ T.cap := by
  have hj := T.J_ge
  unfold cap blockCost
  have : 0 ≤ T.J := by linarith
  positivity

/-- Pointwise multiplicity bound extended by zero off the walk. Keeping
the indicator avoids integrating a positive constant over the entire line. -/
private lemma received_le (marks : T.HasMarks) (piece : Consecutive T.levels B) (t : ℝ) :
    (∑ j ∈ B, ∑ n ∈ T.tests, T.receive j n t) ≤
      T.cap * (box 0 T.L t + 1 / T.H * ∑ j ∈ B, T.w j t) := by
  simp_rw [T.receive_eq]
  by_cases ht : t ∈ Set.Icc 0 T.L
  · rw [box_one ht]
    have bound : Bounds (T.atTime t) :=
      ⟨T.M_ge, T.J_ge, T.H_ge, fun i hi => T.weight i hi t,
        fun i hi k hk => (T.prob i hi k hk t).2⟩
    have h := pointwise_record_bound bound (marks t ht) piece
    rw [sum_filter_of_ne] at h
    · exact h
    · intro i hi hn
      refine lt_of_le_of_ne (T.weight i (piece.subset hi) t).1 fun he => hn ?_
      unfold Data.charge
      change 0 = (T.atTime t).weight i at he
      rw [← he, zero_mul]
  have hz : ∀ j ∈ B, (T.atTime t).charge j = 0 := by
    intro j hj
    have hzero : (T.atTime t).weight j = 0 := T.zero j (piece.subset hj) t ht
    unfold Data.charge
    rw [hzero, zero_mul]
  rw [sum_eq_zero hz, sum_eq_zero (fun j hj => T.zero j (piece.subset hj) t ht),
      mul_zero, add_zero]
  exact mul_nonneg T.cap_nonneg (box_nonneg _ _ _)

/-- Unshortened arclength integral of the sum of profiles on a range of levels. -/
def mass (B : Finset ℕ) : ℝ := ∫ t, ∑ j ∈ B, T.w j t

lemma mass_nonneg (piece : Consecutive T.levels B) : 0 ≤ T.mass B :=
  integral_nonneg fun t => sum_nonneg fun j hj => (T.weight j (piece.subset hj) t).1

/-- Integral version of (7), using only the selection and transfer
hypotheses. No joint measurability of a choice of mark is required. -/
theorem received_mass (marks : T.HasMarks) (piece : Consecutive T.levels B) :
    (∑ j ∈ B, ∑ n ∈ T.tests, ∫ t, T.receive j n t) ≤
      T.cap * (T.L + 1 / T.H * T.mass B) := by
  have hw := integrable_finsetSum B (f := T.w) fun _ hj => T.weight_int (piece.subset hj)
  have hi (j : ℕ) (hj : j ∈ B) :=
    integrable_finsetSum T.tests (f := T.receive j)
      fun _ hn => T.receive_int (piece.subset hj) hn
  have hj := integrable_finsetSum B hi
  have ub := (box_int 0 T.L).add (hw.const_mul (1 / T.H))
  have h := integral_mono hj (ub.const_mul T.cap) (T.received_le marks piece)
  simp only [Pi.add_apply] at h
  rw [integral_finsetSum B hi, integral_const_mul,
    integral_add (box_int _ _) (hw.const_mul _), box_mass T.length_nonneg, sub_zero,
    integral_const_mul] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun j hB => ?_
  exact (integral_finsetSum T.tests (f := T.receive j) fun _ hn =>
    T.receive_int (piece.subset hB) hn).symm

/-- Cost of a missing test plus the two end strips of width 32R.
The strips may overlap and are allowed to extend past the walk. -/
private def ends (j : ℕ) (t : ℝ) : ℝ :=
  decay j * box 0 T.L t + box 0 (32 * scale j) t + box (T.L - 32 * scale j) T.L t

private lemma ends_int (j : ℕ) : Integrable (T.ends j) :=
  (((box_int 0 T.L).const_mul (decay j)).add (box_int _ _)).add (box_int _ _)

private lemma ends_nonneg (j : ℕ) (t : ℝ) : 0 ≤ T.ends j t :=
  add_nonneg (add_nonneg (mul_nonneg (decay_pos j).le (box_nonneg _ _ _))
    (box_nonneg _ _ _)) (box_nonneg _ _ _)

private lemma ends_mass (j : ℕ) :
    (∫ t, T.ends j t) = decay j * T.L + 64 * scale j := by
  have hr : 0 ≤ 32 * scale j := mul_nonneg (by norm_num) (scale_pos j).le
  unfold ends
  rw [integral_add (f := fun t => decay j * box 0 T.L t + box 0 (32 * scale j) t)
      (((box_int 0 T.L).const_mul _).add (box_int _ _)) (box_int _ _),
    integral_add ((box_int 0 T.L).const_mul _) (box_int _ _), integral_const_mul,
    box_mass T.length_nonneg, box_mass hr, box_mass (sub_le_self T.L hr)]
  ring

/-- An omitted bin or a window outside the walk is covered by the end
and truncation charges. Otherwise we exhibit a tested, fitting bin. -/
private lemma bin_or_ends (hj : j ∈ T.levels) (t : ℝ) :
    T.w j t ≤ T.ends j t ∨
      (32 * scale j ≤ t ∧ t + 32 * scale j ≤ T.L ∧
        ∃ n ∈ T.tests, decay (n+1) < T.w j t ∧ T.w j t ≤ decay n) := by
  by_cases ht : t ∈ Set.Icc 0 T.L
  · have h₁ := (T.weight j hj t).2
    have hd := (decay_pos j).le
    have hleft := box_nonneg 0 (32 * scale j) t
    have hright := box_nonneg (T.L - 32 * scale j) T.L t
    unfold ends
    rw [box_one ht, mul_one]
    by_cases hl : 32 * scale j ≤ t
    · by_cases hr : t + 32 * scale j ≤ T.L
      · by_cases small : T.w j t ≤ decay j
        · left
          linarith
        right
        obtain ⟨k,hk,hk'⟩ := exists_bin (hd.trans_lt (lt_of_not_ge small)) h₁
        have hkj : k ≤ j := by
          by_contra! gt
          have inv : decay k ≤ decay j :=
            inv_anti₀ (scale_pos j) (pow_le_pow_right₀ (by norm_num) gt.le)
          exact small (hk'.trans inv)
        exact ⟨hl,hr,k,T.retained j hj k hkj,hk,hk'⟩
      left
      rw [box_one (show t ∈ Set.Icc (T.L - 32 * scale j) T.L from ⟨by linarith, ht.2⟩)]
      linarith
    left
    rw [box_one (show t ∈ Set.Icc 0 (32 * scale j) from ⟨ht.1, le_of_not_ge hl⟩)]
    linarith
  left
  rw [T.zero j hj t ht]
  exact T.ends_nonneg j t

/-- Radius at the final chord scale, constant for a given pair of indices. -/
def radius (K j n : ℕ) : ℝ := (2 : ℝ) ^ ((j : ℤ) + 5 - (K+n : ℕ))

lemma radius_pos (K j n : ℕ) : 0 < radius K j n := by
  unfold radius
  positivity

/-- Local input, a version of (12) charging only the test n made at
the center. Both contractions must have passed their chord tests. -/
def LocalRecords (B : Finset ℕ) (F G : ℝ → ℝ) (K : ℕ) (γ C : ℝ) : Prop :=
  ∀ j ∈ B, ∀ n ∈ T.tests, ∀ t,
    32 * scale j ≤ t → t + 32 * scale j ≤ T.L →
    decay (n+1) < T.w j t → T.w j t ≤ decay n →
    Good F K j n γ t → Good G K j n γ t →
    T.w j t ≤ C * average (T.receive j n) (radius K j n) t

variable {F G : ℝ → ℝ} {K : ℕ} {γ C : ℝ}

/-- If no error in one of the two chord fits pays for the center,
the corresponding fixed-radius average must pay. -/
private def cost (F G : ℝ → ℝ) (K : ℕ) (γ C : ℝ) (j n : ℕ) (t : ℝ) : ℝ :=
  penalty F K j n γ t + penalty G K j n γ t +
    C * average (T.receive j n) (radius K j n) t

private lemma cost_int (hF : OnWalk F T.L) (hG : OnWalk G T.L)
    (hj : j ∈ T.levels) (hn : n ∈ T.tests) :
    Integrable (T.cost F G K γ C j n) :=
  ((integrable_penalty hF K j n γ).add (integrable_penalty hG K j n γ)).add
    ((average_integrable (T.receive_int hj hn) (radius_pos K j n)).const_mul C)

private lemma covered_at (hγ : 0 < γ) (hC : 0 ≤ C)
    (records : T.LocalRecords B F G K γ C) (piece : Consecutive T.levels B)
    (hj : j ∈ B) (t : ℝ) :
    T.w j t ≤ T.ends j t + ∑ n ∈ T.tests, T.cost F G K γ C j n t := by
  have hmean (n : ℕ) (hn : n ∈ T.tests) :=
    mul_nonneg hC (average_nonneg (T.receive_nonneg (piece.subset hj) hn)
      (radius_pos K j n) t)
  have nonneg (n : ℕ) (hn : n ∈ T.tests) : 0 ≤ T.cost F G K γ C j n t :=
    add_nonneg (add_nonneg (penalty_nonneg _ _ _ _ _ _) (penalty_nonneg _ _ _ _ _ _))
      (hmean n hn)
  rcases T.bin_or_ends (piece.subset hj) t with he|⟨hl,hr,n,hn,lo,hi⟩
  · exact he.trans (le_add_of_nonneg_right (sum_nonneg nonneg))
  refine le_trans ?_ ((single_le_sum nonneg hn).trans
    (le_add_of_nonneg_left (T.ends_nonneg j t)))
  have p := penalty_nonneg F K j n γ t
  have q := penalty_nonneg G K j n γ t
  have v := hmean n hn
  unfold cost
  by_cases f : Good F K j n γ t
  · by_cases g : Good G K j n γ t
    · exact (records j hj n hn t hl hr lo hi f g).trans
        (le_add_of_nonneg_left (add_nonneg p q))
    · linarith only [p, v, hi, decay_le_penalty hγ g]
  · linarith only [q, v, hi, decay_le_penalty hγ f]

/-- Integrate each retained test at its own fixed radius, before any
sum over n. Its total contribution is twice the received mass. -/
private lemma cost_mass (hF : OnWalk F T.L) (hG : OnWalk G T.L)
    (hj : j ∈ T.levels) (hn : n ∈ T.tests) :
    (∫ t, T.cost F G K γ C j n t) =
      (∫ t, penalty F K j n γ t) + (∫ t, penalty G K j n γ t) +
        (2 * C) * (∫ t, T.receive j n t) := by
  have hf := integrable_penalty hF K j n γ
  have hg := integrable_penalty hG K j n γ
  have hk := average_integrable (T.receive_int hj hn) (radius_pos K j n)
  unfold cost
  rw [integral_add (f := fun t => penalty F K j n γ t + penalty G K j n γ t)
    (hf.add hg) (hk.const_mul C), integral_add hf hg, integral_const_mul,
    integral_average (T.receive_int hj hn) (radius_pos K j n)]
  ring

private lemma at_level (hF : OnWalk F T.L) (hG : OnWalk G T.L)
    (hγ : 0 < γ) (hC : 0 ≤ C) (records : T.LocalRecords B F G K γ C)
    (piece : Consecutive T.levels B) (hj : j ∈ B) :
    (∫ t, T.w j t) ≤ decay j * T.L + 64 * scale j +
      ((∑ n ∈ T.tests, ∫ t, penalty F K j n γ t) +
       (∑ n ∈ T.tests, ∫ t, penalty G K j n γ t) +
        (2 * C) * (∑ n ∈ T.tests, ∫ t, T.receive j n t)) := by
  have hi (n : ℕ) (hn : n ∈ T.tests) : Integrable (T.cost F G K γ C j n) :=
    T.cost_int hF hG (piece.subset hj) hn
  have result := integral_mono (T.weight_int (piece.subset hj))
    ((T.ends_int j).add (integrable_finsetSum T.tests hi))
    (T.covered_at hγ hC records piece hj)
  simp only [Pi.add_apply] at result
  rw [integral_add (T.ends_int j) (integrable_finsetSum T.tests hi),
    T.ends_mass, integral_finsetSum T.tests hi] at result
  refine result.trans_eq ?_
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact congrArg (_ + ·) (sum_congr rfl fun _ hn =>
    T.cost_mass hF hG (piece.subset hj) hn)

/-- The precise accounting before enlarging to a common constant. There
is no dependence on the number of levels, bins or changes of direction. -/
theorem mass_bound (hF : OnWalk F T.L) (hG : OnWalk G T.L)
    (hγ : 0 < γ) (hC : 0 ≤ C) (records : T.LocalRecords B F G K γ C)
    (piece : Consecutive T.levels B) (marks : T.HasMarks)
    {R : ℝ} (hR : 0 ≤ R) (through : ∀ j ∈ B, scale j ≤ R) :
    T.mass B ≤ 2 * T.L + 128 * R + 2 * budget K γ * T.L +
      2 * C * (T.cap * (T.L + 1 / T.H * T.mass B)) := by
  have h := sum_le_sum (s := B) (fun _ hj => T.at_level hF hG hγ hC records piece hj)
  simp only [sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at h
  have sd : ∑ j ∈ B, decay j ≤ 2 := by
    simpa [decay, scale] using dyadic_sum B 0 (fun _ _ => Nat.zero_le _)
  have endsBound : (∑ j ∈ B, decay j) * T.L + 64 * (∑ j ∈ B, scale j) ≤
      2 * T.L + 128 * R := by
    linarith only [mul_le_mul_of_nonneg_right sd T.length_nonneg, scale_sum B R hR through]
  have failBound := add_le_add (sum_integral_penalty_le hF K hγ B T.tests)
    (sum_integral_penalty_le hG K hγ B T.tests)
  have gainBound := mul_le_mul_of_nonneg_left (T.received_mass marks piece)
    (show 0 ≤ 2 * C by positivity)
  unfold mass
  rw [integral_finsetSum B (f := T.w) (fun _ hj => T.weight_int (piece.subset hj))]
  refine h.trans ?_
  have eqM : (∑ j ∈ B, ∫ t, T.w j t) = T.mass B :=
    (integral_finsetSum B (f := T.w) (fun _ hj => T.weight_int (piece.subset hj))).symm
  rw [eqM]
  linarith only [endsBound, failBound, gainBound]

/-- One possible constant C₄. Keep H out of this definition so that
the subsequent choice H ≥ 2 C₄ is legitimate. -/
def coefficient (K : ℕ) (γ C M J : ℝ) : ℝ :=
  130 + 2 * budget K γ + 2 * C * (3 * blockCost M J)

/-- Equation (13) on an arbitrary consecutive set of dyadic levels,
including the empty prefix. -/
theorem estimate (hF : OnWalk F T.L) (hG : OnWalk G T.L)
    (hγ : 0 < γ) (hC : 0 ≤ C) (records : T.LocalRecords B F G K γ C)
    (piece : Consecutive T.levels B) (marks : T.HasMarks)
    {R : ℝ} (hR : 0 ≤ R) (through : ∀ j ∈ B, scale j ≤ R) :
    T.mass B ≤ coefficient K γ C T.M T.J * (T.L + R) +
      coefficient K γ C T.M T.J / T.H * T.mass B := by
  refine (T.mass_bound hF hG hγ hC records piece marks hR through).trans ?_
  change _ ≤ (130 + 2 * budget K γ + 2 * C * T.cap) * _ + (130 + 2 * budget K γ +
      2 * C * T.cap) / T.H * _
  have b := budget_nonneg K γ
  have e := T.cap_nonneg
  have l := T.length_nonneg
  have m := T.mass_nonneg piece
  have hh : 0 < T.H := by linarith only [T.H_ge]
  simp only [div_eq_mul_inv]
  linarith only [l, hR, mul_nonneg b hR, mul_nonneg (mul_nonneg hC e) hR,
    mul_nonneg (inv_nonneg.mpr hh.le) m, mul_nonneg b (mul_nonneg (inv_nonneg.mpr hh.le) m)]

end Table

#print axioms scale_sum
#print axioms Table.weight_int
#print axioms Table.receive_nonneg
#print axioms Table.receive_int
#print axioms Table.cap_nonneg
#print axioms Table.mass_nonneg
#print axioms Table.received_mass
#print axioms Table.radius_pos
#print axioms Table.mass_bound
#print axioms Table.estimate

end GNRS.Windows
