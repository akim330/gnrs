import Proofs.Combinatorics.GNRSExtendPerturb

/-!
# The local lower estimate in a padded cell

For the short-pair part of `lem:loc` in `Papers/gnrs-article.tex`,
any bit disagreement gives a gap at least the lesser endpoint weight
in the perturbation alone. Bound that gap by the sum of the absolute
differences of the preliminary field and of the height. After correction
the first is paid with factor one quarter and the second in full.
-/

noncomputable section
namespace GNRS.Extend
open Assembly Cells Real Finset

variable {V ι : Type*} [MetricSpace V] {h : V → ℝ}
  (P : Family V ι) (M : Law V) {β α r : ℝ}

/-- A bit change is seen in the preliminary sweep, or in the prescribed
height, or partly in both. -/
lemma detect (h : V → ℝ) {x y : V} (hx : r ≤ P.weight x) (hy : r ≤ P.weight y)
    (i : M.Ω) :
    r * (if M.bit i x = M.bit i y then 0 else M.w i) ≤
      M.w i * |field P M h i x - field P M h i y| + M.w i * |h x - h y| := by
  rw [← mul_add]
  by_cases he : M.bit i x = M.bit i y
  · rw [ite_eq_left he, mul_zero]
    exact mul_nonneg (M.pos i) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  rw [ite_eq_right he, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (M.pos i)
  have ht := abs_sub (field P M h i x - field P M h i y) (h x - h y)
  apply le_trans _ ht
  unfold field
  cases hx' : M.bit i x <;> cases hy' : M.bit i y <;>
    simp only [hx', hy', Bool.false_eq_true, ite_false, ite_true] at he ⊢
  · exact (he trivial).elim
  · rw [show h x + 0 - (h y + P.weight y) - (h x - h y) = -P.weight y by ring, abs_neg]
    exact hy.trans (le_abs_self _)
  · rw [show h x + P.weight x - (h y + 0) - (h x - h y) = P.weight x by ring]
    exact hx.trans (le_abs_self _)
  · exact (he trivial).elim

/-- Sum the bit detections and compare with the simultaneous corrected
law. The factor five is the sum of the two payments above. -/
theorem detected (hm : M.mass = 1) (L : Law V)
    (hl : ∀ x y, L.oneMass x - L.oneMass y = h x - h y)
    (hc : ∀ x y, (∑ i, M.w i * |field P M h i x - field P M h i y|) / 4 ≤ L.cost x y)
    {x y : V} (hx : r ≤ P.weight x) (hy : r ≤ P.weight y) :
    r * M.cost x y ≤ 5 * L.cost x y := by
  have hh := mass_le_cost L x y
  rw [hl] at hh
  have ht := sum_le_sum (s := univ) fun i _ => detect P M h hx hy i
  unfold Law.mass at hm
  rw [← mul_sum, sum_add_distrib, ← sum_mul, hm, one_mul] at ht
  change r * M.cost x y ≤ _ at ht
  linarith only [hc x y, hh, ht]

/-- Fixed-cell gain factor before mixing the padded partitions. -/
def nearFactor (α β : ℝ) : ℝ := α * exp (-4) * β / 20

lemma nearFactor_pos (ha : 0 < α) (hb : 0 < β) : 0 < nearFactor α β := by
  unfold nearFactor
  positivity

/-- Once both endpoint weights reach half the padded radius, the
marked lower bound cancels the radius. -/
theorem near_law [Fintype V] [Fintype ι] (hh : ∀ x y, |h x - h y| ≤ dist x y)
    (ha : 0 < α)
    (diam : ∀ i, ∀ x ∈ P.cell i, ∀ y ∈ P.cell i, dist x y ≤ P.size i)
    (law : ∀ i, Inside dist h β (P.cell i)) :
    ∃ L : Law V, (∀ x y, L.oneMass x - L.oneMass y = h x - h y) ∧
      (∀ x y, L.cost x y ≤ dist x y) ∧
      ∀ i, ∀ x ∈ P.cell i, ∀ y ∈ P.cell i, α / 2 * P.size i ≤ P.weight x →
        α / 2 * P.size i ≤ P.weight y → nearFactor α β * dist x y ≤ L.cost x y := by
  obtain ⟨N, hn, hd⟩ := marks P diam law
  obtain ⟨L, hl, hu, hc⟩ := correct_sweep N.w N.pos (field P N h) (field_drop P N h hh hn hd)
  refine ⟨L, hl, hu, ?_⟩
  intro i x hx y hy hx' hy'
  have ht := detected P N hn L hl hc hx' hy'
  have hr := P.pos i
  have he := (mul_le_mul_of_nonneg_left (hd i x hx y hy).1
    (show 0 ≤ α / 2 * P.size i by positivity)).trans ht
  have heq : α / 2 * P.size i * (exp (-4) / (2 * P.size i) * (β * dist x y)) =
      5 * (nearFactor α β * dist x y) := by
    unfold nearFactor
    field_simp
    ring
  linarith only [he, heq]

#print axioms detect
#print axioms detected
#print axioms nearFactor_pos
#print axioms near_law

end GNRS.Extend
