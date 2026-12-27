import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From local planar certificates to one simultaneous lower bound

This is the finite averaging argument of the pinned
`Research/Sources/OpenAI-Planar/build/sections/assembly.tex`, lines 188–269.
It uses two one-step estimates from the construction. Prior to the test a
chart split can remove an outcome from eligibility. After a successful test a
change at either endpoint, or at a separating tip, can damage its label mass.
Both estimates sum by the same telescoping argument, in opposite time orders.

The costs here are the sum of the refined A and unrefined B costs. The final
radial law additionally gives each system weight one half. The geometric
construction producing the local estimates is a hypothesis of `lower`.
-/

noncomputable section
open scoped Classical
open Finset
namespace GNRS.Column.Separation

variable {m : ℕ} {p b C M Q : ℝ}

/-- The two spacing inequalities cleared of denominators. The same spacing
and the same one-step constants work across all graphs and all distances. -/
structure Spacing (m : ℕ) (b C M : ℝ) : Prop where
  count : 0 < m
  gain : 0 < b
  split : 0 ≤ C
  move : 0 ≤ M
  coarse : 80 * C < (2 : ℝ) ^ m - 1
  fine : 12 * M < b * (2 ^ m - 1)

/-- The extra lower bound A lets the construction also impose its support
and small-ball requirements before it chooses any vertex distances. -/
theorem exists_spacing (hb : 0 < b) (hC : 0 ≤ C) (hM : 0 ≤ M) (A : ℝ) :
    ∃ m : ℕ, Spacing m b C M ∧ A < (2 : ℝ) ^ m := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt
    (max A (max (80 * C + 1) (12 * M / b + 1))) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨hA, hrest⟩ := max_lt_iff.mp hm
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hrest
  refine ⟨m, ⟨?_, hb, hC, hM, by linarith only [h₁], ?_⟩, hA⟩
  · by_contra! he
    rw [Nat.eq_zero_of_le_zero he, pow_zero] at h₁
    linarith
  · rw [mul_comm b, ← div_lt_iff₀ hb]
    linarith only [h₂]

/-- A sequence whose kth increase is at most A/Q^(k+1) gains at most
A/(Q-1) altogether. The proof also allows decreases and zero steps. -/
theorem drift (hQ : 1 < Q) {A : ℝ} (hA : 0 ≤ A) (f : ℕ → ℝ) (n : ℕ)
    (step : ∀ k < n, f (k + 1) - f k ≤ A * (Q⁻¹) ^ (k + 1)) :
    f n - f 0 ≤ A / (Q - 1) := by
  have h : 0 < Q := zero_lt_one.trans hQ
  rw [le_div_iff₀ (sub_pos.mpr hQ), ← sum_range_sub f n, Finset.sum_mul]
  calc
    _ ≤ ∑ k ∈ range n, (A * (Q⁻¹) ^ k - A * (Q⁻¹) ^ (k + 1)) := by
      refine sum_le_sum fun k hk => ?_
      refine (mul_le_mul_of_nonneg_right (step k (mem_range.mp hk))
        (sub_nonneg.mpr hQ.le)).trans_eq ?_
      rw [mul_sub, mul_one, pow_succ, mul_assoc A _ Q, mul_assoc _ Q⁻¹ Q,
        inv_mul_cancel₀ h.ne', mul_one]
    _ = A - A * (Q⁻¹) ^ n := by
      simpa using sum_range_sub' (fun k => A * (Q⁻¹) ^ k) n
    _ ≤ A := sub_le_self _ (by positivity)

variable {Ω : Type*} [Fintype Ω]

/-- Finite execution probability. The labels within any fixed execution
have already been integrated when computing its separation cost. -/
def mass (w : Ω → ℝ) (E : Ω → Prop) : ℝ := ∑ ω, if E ω then w ω else 0

/-- Conditional bounds over the disjoint histories of a finite execution
tree add to an unconditional one. Histories with zero weight are allowed.
Take f and g to be weighted indicators, with the probability factor
included on the appropriate side. -/
theorem sum_histories {H : Type*} [Fintype H] [DecidableEq H]
    (past : Ω → H) (f g : Ω → ℝ)
    (local_bound : ∀ h, (∑ ω with past ω = h, f ω) ≤ ∑ ω with past ω = h, g ω) :
    (∑ ω, f ω) ≤ ∑ ω, g ω := by
  rw [← Finset.sum_fiberwise univ past f, ← Finset.sum_fiberwise univ past g]
  exact sum_le_sum fun h _ => local_bound h

/-- If both charts were intact before a step and are no longer intact
after it, this step incurred a loss. Other outcomes cannot raise the
net loss, even if identifiers happen to agree again. -/
theorem mass_loss {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (E F : Ω → Prop) :
    mass w E - mass w F ≤ mass w (fun ω => E ω ∧ ¬ F ω) := by
  unfold mass
  rw [← sum_sub_distrib]
  refine sum_le_sum fun ω _ => ?_
  by_cases he : E ω <;> by_cases hf : F ω <;> simp [he, hf, hw]

/-- Index the coarse history backwards from the test. Before the very
first step all labels use the same chart in both systems. At index zero,
just before the test, at least half the total probability remains. -/
theorem preserved {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hn : ∑ ω, w ω = 1)
    (hC : 0 ≤ C) (hspace : 80 * C < Q - 1) (n : ℕ) (kept : ℕ → Ω → Prop)
    (initial : ∀ ω, kept n ω)
    (loss : ∀ k < n, mass w (fun ω => kept (k + 1) ω ∧ ¬ kept k ω) ≤
      40 * C * (Q⁻¹) ^ (k + 1)) :
    1 / 2 ≤ mass w (kept 0) := by
  have hQ : 1 < Q := by linarith
  have total := drift hQ (by positivity : 0 ≤ 40 * C) (fun k => mass w (kept k)) n
    (fun k hk => (mass_loss hw _ _).trans (loss k hk))
  have start : mass w (kept n) = 1 := by simp [mass, initial, hn]
  have small : 40 * C / (Q - 1) < 1 / 2 := by
    rw [div_lt_iff₀ (sub_pos.mpr hQ)]
    linarith only [hspace]
  linarith only [start, total, small]

/-- Track surviving certificate mass forward from the successful step.
At most three memberships per label matter, including the tip in the
component case. The bound holds for any finite number of finer steps. -/
theorem survives (hQ : 1 < Q) (hM : 0 ≤ M)
    (hspace : 12 * M < b * (Q - 1)) {r : ℝ} (hr : 0 < r) (n : ℕ)
    (cert : ℕ → ℝ) (gain : b * r ≤ cert 0)
    (damage : ∀ k < n, cert k - cert (k + 1) ≤ 3 * M * r * (Q⁻¹) ^ (k + 1)) :
    b * r / 2 ≤ cert n := by
  have bound := drift hQ (by positivity : 0 ≤ 3 * M * r) (fun k => -cert k) n
    (fun k hk => by simpa only [neg_sub_neg] using damage k hk)
  have small : 3 * M * r / (Q - 1) ≤ b * r / 2 := by
    rw [div_le_iff₀ (sub_pos.mpr hQ)]
    linarith only [mul_lt_mul_of_pos_right hspace hr, mul_nonneg hM hr.le]
  linarith only [bound, small, gain]

/-- The one-step data at a designated scale r in a fixed schedule.
The chart events refer to the ball of radius 20r. Success is measured
jointly with retention of both charts. The certificate can depend on the
execution, including which of the three separation mechanisms worked.
The actual outcome costs c are fixed before selecting a pair's witnesses. -/
def Trial (Q p b C M d : ℝ) (w c : Ω → ℝ) : Prop :=
  ∃ (r : ℝ) (coarse fine : ℕ) (kept : ℕ → Ω → Prop) (success : Ω → Prop),
    0 < r ∧ r ≤ d ∧ d < 2 * r ∧
    (∀ ω, kept coarse ω) ∧
    (∀ k < coarse, mass w (fun ω => kept (k + 1) ω ∧ ¬ kept k ω) ≤
      40 * C * (Q⁻¹) ^ (k + 1)) ∧
    p * mass w (kept 0) ≤ mass w success ∧
    ∀ ω, success ω → ∃ cert : ℕ → ℝ, b * r ≤ cert 0 ∧
      (∀ k < fine, cert k - cert (k + 1) ≤ 3 * M * r * (Q⁻¹) ^ (k + 1)) ∧
      cert fine ≤ c ω

/-- In the designated schedule, at least half the probability is eligible,
a proportion at least p of those succeed, and at least half the gain
survives. The last factor of two comes from the dyadic distance range. -/
theorem Trial.expected {d : ℝ} {w c : Ω → ℝ}
    (T : Trial (2 ^ m) p b C M d w c) (S : Spacing m b C M) (hp : 0 < p)
    (hw : ∀ ω, 0 ≤ w ω) (hn : ∑ ω, w ω = 1) (hc : ∀ ω, 0 ≤ c ω) :
    p * b / 8 * d ≤ ∑ ω, w ω * c ω := by
  obtain ⟨r, n, l, kept, success, hr, _, hd, init, loss, freq, hit⟩ := T
  have intact := preserved hw hn S.split S.coarse n kept init loss
  have hQ : 1 < (2 : ℝ) ^ m := by linarith only [S.coarse, S.split]
  have hb := S.gain
  calc
    _ ≤ p * (1 / 2) * (b * r / 2) := by
      linarith only [mul_le_mul_of_nonneg_left hd.le (mul_pos hp hb).le]
    _ ≤ mass w success * (b * r / 2) := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left intact hp.le).trans freq) (by positivity)
    _ ≤ _ := by
      rw [mass, Finset.sum_mul]
      refine sum_le_sum fun ω _ => ?_
      split
      · rename_i he
        obtain ⟨cert, gain, damage, final⟩ := hit ω he
        exact mul_le_mul_of_nonneg_left
          ((survives hQ S.move S.fine hr l cert gain damage).trans final) (hw ω)
      · rw [zero_mul]
        exact mul_nonneg (hw ω) (hc ω)

/-- One finite mixture, lower bounded simultaneously on all pairs.
The designated schedule can depend on the pair, but its weight, its
execution distribution and all its output costs cannot. Zero distances
need no trial, so the empty and singleton cases are harmless. -/
theorem lower {V : Type*} {Ω : Fin m → Type*} [∀ i, Fintype (Ω i)]
    {d : V → V → ℝ} {w : ∀ i, Ω i → ℝ} {c : ∀ i, Ω i → V → V → ℝ}
    (S : Spacing m b C M) (hp : 0 < p) (hw : ∀ i ω, 0 ≤ w i ω)
    (hn : ∀ i, ∑ ω, w i ω = 1) (hc : ∀ i ω x y, 0 ≤ c i ω x y)
    (trial : ∀ x y, 0 < d x y → ∃ i,
      Trial (2 ^ m) p b C M (d x y) (w i) (fun ω => c i ω x y)) :
    ∀ x y, p * b / (8 * (m : ℝ)) * d x y ≤
      (∑ i, ∑ ω, w i ω * c i ω x y) / (m : ℝ) := by
  intro x y
  have hm : 0 < (m : ℝ) := by exact_mod_cast S.count
  have nn (i : Fin m) : 0 ≤ ∑ ω, w i ω * c i ω x y :=
    sum_nonneg fun ω _ => mul_nonneg (hw i ω) (hc i ω x y)
  rw [div_mul_eq_div_div, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hm.le
  rcases le_or_gt (d x y) 0 with hd | hd
  · exact (mul_nonpos_of_nonneg_of_nonpos (by have := S.gain; positivity) hd).trans
      (sum_nonneg fun i _ => nn i)
  obtain ⟨i, T⟩ := trial x y hd
  exact (T.expected S hp (hw i) (hn i) (fun ω => hc i ω x y)).trans
    (single_le_sum (fun j _ => nn j) (mem_univ i))

#print axioms exists_spacing
#print axioms drift
#print axioms sum_histories
#print axioms mass_loss
#print axioms preserved
#print axioms survives
#print axioms Trial.expected
#print axioms lower

end GNRS.Column.Separation
