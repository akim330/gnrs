import Proofs.Combinatorics.GNRSExtendMark

/-!
# Directed control of the marked cell perturbation

The proof of `lem:loc` in `Papers/gnrs-article.tex` centers its bits
before sweeping. Here we use the preliminary sweep of `h + w Y` and
the height correction `eq:correct`. At a within-cell pair its positive
drop is at most the height slack plus the cell radius times the bit
drop. Across cells the slack alone suffices. Each expected drop is
therefore at most twice the slack, and scaling by one quarter pays for
the correction. This avoids dividing by a height slack, even at zero.
-/

noncomputable section
namespace GNRS.Extend
open Assembly Cells Finset

variable {V ι : Type*}

lemma mass_le_cost (L : Law V) (x y : V) : |L.oneMass x - L.oneMass y| ≤ L.cost x y := by
  have hn (x y : V) : 0 ≤ L.dropMass x y := by
    apply sum_nonneg
    intro i _
    split
    · exact L.pos i
    · exact le_rfl
  rw [← L.drop_sub, ← L.drop_add]
  exact abs_le.mpr ⟨by linarith only [hn x y], by linarith only [hn y x]⟩

variable [MetricSpace V] {h : V → ℝ}

/-- Turn averaged scalar functions into a prescribed-height law.
Only their expected positive drops enter the hypothesis. -/
theorem correct_sweep [Fintype V] {α : Type} [Fintype α] (w : α → ℝ)
    (hw : ∀ i, 0 ≤ w i) (f : α → V → ℝ)
    (drop : ∀ x y, (∑ i, w i * max (f i x - f i y) 0) ≤ 2 * slack h x y) :
    ∃ L : Law V, (∀ x y, L.oneMass x - L.oneMass y = h x - h y) ∧
      (∀ x y, L.cost x y ≤ dist x y) ∧
      ∀ x y, (∑ i, w i * |f i x - f i y|) / 4 ≤ L.cost x y := by
  obtain ⟨N, hn, hc⟩ := Law.sweep_drop w hw f
  let M := N.scale (1 / 4) (by norm_num)
  have hd (x y : V) : 2 * M.dropMass x y ≤ dist x y + h x - h y := by
    unfold M
    rw [Law.drop_scale, hn]
    change _ ≤ slack h x y
    linarith only [drop x y]
  obtain ⟨L, hl, hu⟩ := M.correct_dominated h dist dist_comm hd
  refine ⟨L, hl, fun x y => (hu x y).2, ?_⟩
  intro x y
  apply le_trans _ (hu x y).1
  unfold M
  rw [Law.scale_cost, hc, one_div, inv_mul_eq_div]

variable (P : Family V ι) (M : Law V) (h : V → ℝ)

/-- Uncentered marked perturbation, with zero weight off the cells. -/
def field (i : M.Ω) (x : V) : ℝ := h x + if M.bit i x then P.weight x else 0

variable (hh : ∀ x y, |h x - h y| ≤ dist x y)
include hh

/-- In the absence of a bit drop, Lipschitz continuity of the weight
bounds the change of the perturbation by the distance. -/
lemma field_step {x : V} {R : ℝ} (hx : P.weight x ≤ R) (i : M.Ω) (y : V) :
    max (field P M h i x - field P M h i y) 0 ≤
      slack h x y + if M.bit i x = true ∧ M.bit i y = false then R else 0 := by
  have hs := (slack_bounds hh x y).1
  have hw := P.step x y
  have hn := P.nonneg y
  have hu := P.nonneg x
  have hd := dist_nonneg (x := x) (y := y)
  unfold field slack at *
  cases M.bit i x <;> cases M.bit i y <;> simp only [Bool.true_eq_false, Bool.false_eq_true,
    true_and, false_and, ite_false, ite_true] <;>
    exact max_le (by linarith only [hx, hw, hn, hd]) (by linarith only [hs, hu, hx])

/-- Across cells, even a bit drop costs at most the distance. -/
lemma field_across {x y : V} (hx : P.weight x ≤ dist x y) (i : M.Ω) :
    max (field P M h i x - field P M h i y) 0 ≤ slack h x y := by
  refine max_le ?_ (slack_bounds hh _ _).1
  unfold field slack
  cases M.bit i x <;> cases M.bit i y <;>
    simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    linarith only [hx, P.nonneg y, dist_nonneg (x := x) (y := y)]

/-- Sum the one-row inequalities and apply the marked directed bound
when the endpoints share a cell. -/
theorem field_drop {β : ℝ} (hm : M.mass = 1)
    (mark : ∀ j, Marked M h β (P.size j) (P.cell j)) (x y : V) :
    (∑ i, M.w i * max (field P M h i x - field P M h i y) 0) ≤ 2 * slack h x y := by
  have hs := (slack_bounds hh x y).1
  unfold Law.mass at hm
  by_cases hc : ∃ j, x ∈ P.cell j ∧ y ∈ P.cell j
  · obtain ⟨j, hx, hy⟩ := hc
    have hu := (mark j x hx y hy).2
    apply le_trans (b := slack h x y + P.size j * M.dropMass x y)
    · rw [← one_mul (slack h x y), ← hm, sum_mul, Law.dropMass, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      apply (mul_le_mul_of_nonneg_left
        (field_step P M h hh (P.le_size hx) i y) (M.pos i)).trans_eq
      split <;> ring
    · linarith only [hs, hu]
  · have hw : P.weight x ≤ dist x y := by
      by_cases hm' : ∃ j, x ∈ P.cell j
      · obtain ⟨j, hj⟩ := hm'
        exact P.across hj fun hy => hc ⟨j, hj, hy⟩
      · rw [P.outside (not_exists.mp hm')]
        exact dist_nonneg
    have hu := sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_left (field_across P M h hh hw i) (M.pos i)
    rw [← sum_mul, hm, one_mul] at hu
    exact hu.trans (by linarith only [hs])

#print axioms mass_le_cost
#print axioms correct_sweep
#print axioms field_step
#print axioms field_across
#print axioms field_drop

end GNRS.Extend
