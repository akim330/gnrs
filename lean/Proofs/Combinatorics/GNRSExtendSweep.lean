import Proofs.Combinatorics.GNRSExtendBall

/-!
# Summing the terminal fractions with one common variation estimate

Sweep the functions of `lem:extend` using the weights of the terminal
law. The resulting ambient law has exactly the old disagreement costs
on terminals. For an ordered pair, only the rows that change in a single
terminal ball of radius `16R` contribute. Their combined directed drop
is at most `256 U` times the ambient slack.
-/

noncomputable section
open scoped Classical
namespace GNRS
open Assembly Finset

/-- The positive part of the difference is the directed drop of the
scalar sweep. This also holds for an arbitrary nonnegative mixture. -/
theorem Assembly.Law.sweep_drop {V : Type*} [Fintype V] {ι : Type} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (f : ι → V → ℝ) :
    ∃ L : Law V, (∀ x y, L.dropMass x y = ∑ i, w i * max (f i x - f i y) 0) ∧
      ∀ x y, L.cost x y = ∑ i, w i * |f i x - f i y| := by
  obtain ⟨L, hm, hd⟩ := Law.weighted_sweep w hw f
  refine ⟨L, fun x y => ?_, hd⟩
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  rw [Law.drop_twice, hd, hm, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  rcases le_total 0 (f i x - f i y) with h | h
  · rw [abs_of_nonneg h, max_eq_left h]
    ring
  · rw [abs_of_nonpos h, max_eq_right h]
    ring

namespace Extend.Ordered

variable {V : Type*} [MetricSpace V] [Finite V] {Z : Set V} {h : V → ℝ}
  {L : Law Z} {c U : ℝ}
  (H : Ordered L (fun x y : Z => dist (x : V) (y : V)) (fun x : Z => h x) (1/4) c U)
  (hh : ∀ x y, |h x - h y| ≤ dist x y)

include H hh in
/-- Constant rows and zero weights can use a zero function. Every
other row uses the two directed minima and clipping. -/
theorem fraction (i : L.Ω) :
    ∃ f : V → ℝ,
      (∀ x y : Z, L.w i * |f x - f y| = if L.bit i x = L.bit i y then 0 else L.w i) ∧
      ∀ x y : V, ∀ z : Z, Metric.infDist x Z = dist x z →
        radius Z x y * (L.w i * max (f x - f y) 0) ≤
          (if ∃ u : Z, dist (z : V) u ≤ 16 * radius Z x y ∧ L.bit i z ≠ L.bit i u
            then L.w i else 0) * (16 * slack h x y) := by
  by_cases hc : ∀ x y, L.bit i x = L.bit i y ∨ L.w i = 0
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · intro x y
      rcases hc x y with he | he <;> simp [he]
    · intro x y z _
      simp only [sub_self, max_self, mul_zero]
      refine mul_nonneg ?_ (mul_nonneg (by norm_num) (slack_bounds hh _ _).1)
      split
      · exact L.pos i
      · exact le_rfl
  push Not at hc
  obtain ⟨x, y, hxy, hw⟩ := hc
  have hp := (L.pos i).lt_of_ne hw.symm
  have hv : (∃ x, L.bit i x = true) ∧ (∃ y, L.bit i y = false) := by
    cases hx : L.bit i x <;> cases hy : L.bit i y
    · exact (hxy (hx.trans hy.symm)).elim
    · exact ⟨⟨y, hy⟩, ⟨x, hx⟩⟩
    · exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    · exact (hxy (hx.trans hy.symm)).elim
  let P : Row Z h := {
    bit := L.bit i
    lip := hh
    active := hv.1
    inactive := hv.2
    gap := by
      intro z u hz hu
      by_contra! hle
      have he := H.rising i hp z u (by linarith only [hle]) hz
      simp only [hu, Bool.false_eq_true] at he }
  refine ⟨P.g, ?_, ?_⟩
  · intro z u
    rw [P.terminal, P.terminal]
    change L.w i * |(if L.bit i z then (1 : ℝ) else 0) -
      (if L.bit i u then 1 else 0)| = _
    cases L.bit i z <;> cases L.bit i u <;> simp
  · intro v w z hz
    rw [mul_left_comm]
    split
    · exact mul_le_mul_of_nonneg_left (P.uniform v w) hp.le
    · rename_i flat
      have he : P.g v = P.g w := by
        by_contra hn
        exact flat (P.varies z hz hn)
      simp [he]

omit [Finite V] in
include H hh in
/-- The row witnesses of change all lie in one common terminal ball.
Its radius depends on the pair but is chosen before summing the rows. -/
theorem swept [Fintype V] (hz : Z.Nonempty) :
    ∃ M : Law V, (∀ x y : Z, M.cost x y = L.cost x y) ∧
      ∀ x y, M.dropMass x y ≤ 256 * U * slack h x y := by
  choose f hf hd using H.fraction hh
  obtain ⟨M, hm, hc⟩ := Law.sweep_drop L.w L.pos f
  refine ⟨M, ?_, ?_⟩
  · intro x y
    rw [hc, Law.cost]
    exact sum_congr rfl fun i _ => hf i x y
  · intro x y
    rw [hm]
    by_cases he : x = y
    · subst y
      simp [slack]
    have hr := radius_pos Z he
    obtain ⟨z, hnear⟩ := nearest hz x
    have ha := sum_le_sum (s := univ) fun i _ => hd i x y z hnear
    rw [← mul_sum, ← sum_mul] at ha
    have hu := H.varying z (16 * radius Z x y) (mul_nonneg (by norm_num) hr.le)
    have hs := mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) (slack_bounds hh x y).1
    apply (mul_le_mul_iff_right₀ hr).mp
    exact (ha.trans (mul_le_mul_of_nonneg_right hu hs)).trans_eq (by ring)

#print axioms Law.sweep_drop
#print axioms fraction
#print axioms swept

end Extend.Ordered
end GNRS
