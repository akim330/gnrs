import Proofs.Combinatorics.GNRSAssemblyGrid
import Mathlib.Data.Int.Interval

/-!
# The simultaneous grid perturbation

For the separator launch of §8 of `Papers/gnrs-article.tex`, take a finite
set of relevant dyadic exponents and a partition at each exponent. The
grid coordinates below consist of the launch-distance coefficient and
one coefficient per (exponent, part label). The scalar is affine in
each coordinate. Its Lipschitz bound is independent of the number of
exponents because at most three bands can be nonzero at each endpoint.
-/

noncomputable section
namespace GNRS.Assembly.Schedule
open Metric Finset

variable {V : Type*} [PseudoMetricSpace V] {k : ℕ} {η : ℝ}

/-- The cap and the positive parts keep every bump nonnegative. -/
lemma bump_nonneg (h : V → ℝ) (label : V → V) (x v : V) {R : ℝ}
    (he : 0 ≤ η) (hr : 0 ≤ R) : 0 ≤ bump h label x η R v := by
  apply div_nonneg _ (by norm_num)
  refine le_min ?_ (le_min (le_max_left ..) (le_max_left ..))
  unfold clearance
  dsimp only
  split
  · exact le_min infDist_nonneg (mul_nonneg he hr)
  · exact mul_nonneg he hr

private lemma clearance_lip (label : V → V) (x : V) (r : ℝ) (v w : V) :
    |clearance label x r v - clearance label x r w| ≤ dist v w := by
  unfold clearance
  dsimp only
  split
  · apply (abs_min_sub_min_le_max ..).trans
    refine max_le ?_ (by simp)
    rw [← Real.dist_eq]
    exact ((lipschitz_infDist_pt (s := {y | label y ≠ label x})).dist_le_mul v w).trans (by simp)
  · simp

/-- For one fixed part the three terms of the minimum are contractions.
The factor of six has already been included in the bump. -/
lemma bump_lip {h : V → ℝ} (lip : ∀ v w, |h v - h w| ≤ dist v w)
    (label : V → V) (x : V) (η R : ℝ) (v w : V) :
    |bump h label x η R v - bump h label x η R w| ≤ dist v w / 6 := by
  unfold bump
  rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 6)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (abs_min_sub_min_le_max ..).trans
  refine max_le (clearance_lip ..) ((abs_min_sub_min_le_max ..).trans (max_le ?_ ?_))
  · apply (abs_max_sub_max_le_max ..).trans
    simpa only [sub_self,abs_zero,sub_sub_sub_cancel_right] using
      (max_le (a := (0:ℝ)) dist_nonneg (lip v w))
  · apply (abs_max_sub_max_le_max ..).trans
    rw [sub_self,abs_zero,sub_sub_sub_cancel_left,abs_sub_comm]
    exact max_le dist_nonneg (lip v w)

/-- In distinct parts, the other endpoint witnesses an upper bound on
the distance to the complement, without using any padding event. -/
private theorem different {label : V → V} {v w : V} (ne : label v ≠ label w)
    (h : V → ℝ) (η R : ℝ) : bump h label v η R v ≤ dist v w / 6 := by
  have out : w ∈ {y | label y ≠ label v} := ne.symm
  unfold bump clearance
  rw [dite_eq_left (show {y | label y ≠ label v}.Nonempty from ⟨w,out⟩)]
  exact div_le_div_of_nonneg_right ((min_le_left ..).trans
    ((min_le_left ..).trans (infDist_le_dist_of_mem out))) (by norm_num)

/-- Giving each part its own scalar in `[0,1]` preserves the bound for
that scale. For endpoints in different parts use nonnegativity. -/
theorem part_lip {h : V → ℝ} (lip : ∀ v w, |h v - h w| ≤ dist v w)
    (label : V → V) {R : ℝ} (he : 0 ≤ η) (hr : 0 ≤ R)
    (c : V → ℝ) (low : ∀ i, 0 ≤ c i) (high : ∀ i, c i ≤ 1) (v w : V) :
    |bump h label v η R v * c (label v) - bump h label w η R w * c (label w)| ≤
      dist v w / 6 := by
  by_cases eq : label v = label w
  · have same : bump h label v η R v = bump h label w η R v := by
      unfold bump clearance
      rw [eq]
    rw [same,eq,← sub_mul,abs_mul,abs_of_nonneg (low _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (high _)).trans
      (bump_lip lip label w η R v w)
  · have side (x y : V) (off : label x ≠ label y) :
        0 ≤ bump h label x η R x * c (label x) ∧
        bump h label x η R x * c (label x) ≤ dist x y / 6 :=
      ⟨mul_nonneg (bump_nonneg _ _ _ _ he hr) (low _),
        (mul_le_of_le_one_right (bump_nonneg _ _ _ _ he hr) (high _)).trans
          (different off ..)⟩
    have vx := side v w eq
    have wy := side w v (Ne.symm eq)
    rw [dist_comm w v] at wy
    exact abs_le.mpr ⟨by linarith only [vx.1,wy.2],by linarith only [vx.2,wy.1]⟩

/-- Band constraints, with strict inequalities so that endpoints at a
zero of a positive part never count. -/
def bands (J : Finset ℤ) (r : ℝ) :=
  (univ : Finset J).filter fun z => (2:ℝ)^z.val / 2 < r ∧ r < 4 * (2:ℝ)^z.val

theorem bands_card (J : Finset ℤ) (r : ℝ) : (bands J r).card ≤ 3 := by
  by_cases pos : 0 < r
  · obtain ⟨a,lo,hi⟩ := exists_mem_Ico_zpow pos (show (1:ℝ) < 2 by norm_num)
    have cnt : (Icc (a-1) (a+1)).card = 3 := by rw [Int.card_Icc]; omega
    refine (card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn).trans cnt.le
    intro z hz
    obtain ⟨small,large⟩ := (mem_filter.mp hz).2
    apply mem_Icc.mpr
    constructor
    · by_contra! early
      have gt := zpow_le_zpow_right₀ (show (1:ℝ) ≤ 2 by norm_num)
        (show z.val + 2 ≤ a by omega)
      rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)] at gt
      norm_num at gt
      linarith only [gt,lo,large]
    · by_contra! late
      have gt := zpow_le_zpow_right₀ (show (1:ℝ) ≤ 2 by norm_num)
        (show (a + 1) + 1 ≤ z.val by omega)
      rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0) (a + 1),zpow_one] at gt
      linarith only [gt,hi,small]
  · have empty : bands J r = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      exact pos ((show 0 < (2:ℝ)^z.val / 2 by positivity).trans (mem_filter.mp hz).2.1)
    simp [empty]

/-- Every nonzero contribution belongs to the corresponding open band. -/
theorem bump_off {J : Finset ℤ} {z : J} {h : V → ℝ} {x : V}
    (label : V → V) (he : 0 ≤ η) (off : z ∉ bands J (h x)) :
    bump h label x η (2^z.val) x = 0 := by
  simp only [bands,mem_filter,mem_univ,true_and,not_and] at off
  refine le_antisymm ?_ (bump_nonneg _ _ _ _ he (by positivity))
  apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
  apply (min_le_right ..).trans
  rcases le_or_gt (h x) ((2:ℝ)^z.val / 2) with lo | lo
  · exact (min_le_left ..).trans (max_le le_rfl (sub_nonpos.mpr lo))
  · exact (min_le_right ..).trans (max_le le_rfl (sub_nonpos.mpr (le_of_not_gt (off lo))))

/-- Each endpoint has at most three relevant scales. Restrict the sum
of their differences to the union of these two sets before paying the
one-sixth Lipschitz constant at each scale. -/
theorem bumps_lip (J : Finset ℤ) {h : V → ℝ} (lip : ∀ v w, |h v - h w| ≤ dist v w)
    (label : ℤ → V → V) (he : 0 ≤ η) (c : J → V → ℝ)
    (low : ∀ z i, 0 ≤ c z i) (high : ∀ z i, c z i ≤ 1) (v w : V) :
    let f (z : J) (x : V) := bump h (label z.val) x η (2^z.val) x * c z (label z.val x)
    |(∑ z, f z v) - ∑ z, f z w| ≤ dist v w := by
  intro f
  let S := bands J (h v) ∪ bands J (h w)
  have size : (S.card : ℝ) ≤ 6 := by
    have le := (card_union_le ..).trans (Nat.add_le_add (bands_card J (h v)) (bands_card J (h w)))
    exact_mod_cast le
  have vanish (z : J) (_ : z ∈ univ) (hz : z ∉ S) : f z v - f z w = 0 := by
    obtain ⟨x,y⟩ := not_or.mp (mt mem_union.mpr hz)
    simp only [f,bump_off _ he x,bump_off _ he y,zero_mul,sub_zero]
  rw [← sum_sub_distrib,← sum_subset (subset_univ S) vanish]
  calc
    _ ≤ ∑ z ∈ S, |f z v - f z w| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _z ∈ S, dist v w / 6 := sum_le_sum fun z _ =>
      part_lip lip _ he (by positivity) (c z) (low z) (high z) v w
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_right size (dist_nonneg (x := v) (y := w))]

/-- Small coordinate type, even when the host lives in a higher universe.
`none` is the launch coefficient, `some (z,i)` is the coefficient of the
part numbered `i` at dyadic exponent `z`. -/
abbrev Index (V : Type*) [Fintype V] (J : Finset ℤ) :=
  Option (J × Fin (Fintype.card V))

/-- One block of fresh independent grid samples. -/
abbrev Block (V : Type*) [Fintype V] (J : Finset ℤ) (k : ℕ) :=
  Index V J → Fin (8*k)

lemma grid_range (w : Fin (8*k)) : 0 ≤ grid w ∧ grid w ≤ 1 := by
  have pos : 0 < k := by have := w.isLt; omega
  have one : 1 ≤ (k : ℝ) := by exact_mod_cast pos
  have den : 0 < 8 * (k : ℝ) - 1 := by linarith
  have hi : (w.val : ℝ) + 1 ≤ 8 * (k : ℝ) := by exact_mod_cast w.isLt
  unfold grid
  exact ⟨by positivity,(div_le_iff₀ den).mpr (by linarith only [hi])⟩

variable [Fintype V] {J : Finset ℤ}

/-- The slopes of all grid coordinates of the launch scalar,
prior to division by the list constant. -/
def slope (h : V → ℝ) (label : ℤ → V → V) (η : ℝ) (x : V) : Index V J → ℝ
  | none => h x
  | some (z,i) => if Fintype.equivFin V (label z.val x) = i then
      bump h (label z.val) x η (2^z.val) x else 0

/-- The actual scalar is a sum of its affine terms. The initial `h x`
translates the first grid coefficient from `[0,1]` to `[1,2]`. -/
def noise (h : V → ℝ) (label : ℤ → V → V) (η : ℝ) (w : Block V J k) (x : V) :=
  h x + ∑ i : Index V J, slope h label η x i * grid (w i)

/-- Grouping by scales, just one part can contribute at a point. -/
theorem noise_eq (h : V → ℝ) (label : ℤ → V → V) (η : ℝ) (w : Block V J k) (x : V) :
    noise h label η w x = (1 + grid (w none)) * h x +
      ∑ z : J, bump h (label z.val) x η (2^z.val) x *
        grid (w (some (z,Fintype.equivFin V (label z.val x)))) := by
  rw [noise,Fintype.sum_option,Fintype.sum_prod_type]
  simp only [slope,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  ring

/-- The scalar vanishes on the launch station, where the distance is
zero. This is the exact constraint needed for signed trace preservation. -/
theorem noise_zero {h : V → ℝ} {x : V} (hx : h x = 0)
    (label : ℤ → V → V) (he : 0 ≤ η) (w : Block V J k) :
    noise h label η w x = 0 := by
  rw [noise_eq,hx,mul_zero,zero_add]
  refine sum_eq_zero fun z _ => mul_eq_zero_of_left (bump_off _ he ?_) _
  intro hz
  have lo := (mem_filter.mp hz).2.1
  rw [hx] at lo
  exact lo.not_ge (by positivity)

/-- All grid draws give a three-Lipschitz scalar. One unit comes from
the bumps and two from the translated launch-distance coefficient. -/
theorem noise_lip {h : V → ℝ} (lip : ∀ v w, |h v - h w| ≤ dist v w)
    (label : ℤ → V → V) (he : 0 ≤ η) (w : Block V J k) (x y : V) :
    |noise h label η w x - noise h label η w y| ≤ 3 * dist x y := by
  let c (z : J) (i : V) := grid (w (some (z,Fintype.equivFin V i)))
  have sum := bumps_lip J lip label he c (fun _ _ => (grid_range _).1)
    (fun _ _ => (grid_range _).2) x y
  obtain ⟨lo,hi⟩ := grid_range (w none)
  have head : |(1 + grid (w none)) * h x - (1 + grid (w none)) * h y| ≤ 2 * dist x y := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1 + grid (w none))]
    exact mul_le_mul (by linarith only [hi]) (lip x y) (abs_nonneg _) (by norm_num)
  rw [noise_eq,noise_eq,add_sub_add_comm]
  apply (abs_add_le ..).trans
  exact (add_le_add head sum).trans (by linarith)

#print axioms bump_nonneg
#print axioms bump_lip
#print axioms part_lip
#print axioms bands_card
#print axioms bump_off
#print axioms bumps_lip
#print axioms grid_range
#print axioms noise_eq
#print axioms noise_zero
#print axioms noise_lip
end GNRS.Assembly.Schedule
