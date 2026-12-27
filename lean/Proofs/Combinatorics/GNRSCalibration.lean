import Proofs.Combinatorics.GNRSChopGraph
import Proofs.Combinatorics.GNRSAvailable
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Uniform parameters of the changing-lengths construction

Make the choices in §1 of `Research/GNRSChangingLengths.md` without
any dependence on the size of a graph or its lengths. First choose
the slope `a` from the excluded clique order. The tolerance in the
radial input at slope `a/16` can then be arbitrarily small and positive.
Only after this choice do we specify the mesh scales and discount rate.
-/

noncomputable section
namespace GNRS.Changing
open Chop Windows RecordBlocks

namespace Calibration

/-- Reciprocal of the relative padding radius, enlarged for the coarse
experiment and for the final cells. -/
def C₀ (k : ℕ) : ℝ := 8 / alpha k
def A (k : ℕ) : ℝ := 100000 / alpha k

/-- Width fraction used for the fine partition. -/
def ε (k : ℕ) : ℝ := alpha k / 8

/-- Choose the slope before the tolerance for the walk criterion. -/
def a (k : ℕ) : ℝ := min (1 / 200) (ε k / (2000 * C₀ k))

/-- Lower bound for the factor relating the eventual local metric to
the shortened metric, as in `GNRS.Trace.Patch.c₀`. -/
def c₀ (k : ℕ) := (a k / 8) / 8000

lemma C₀_pos (k) : 0 < C₀ k := div_pos (by norm_num) (alpha_pos k)
lemma A_pos (k) : 0 < A k := div_pos (by norm_num) (alpha_pos k)
lemma eps_pos (k) : 0 < ε k := div_pos (alpha_pos k) (by norm_num)

lemma eps_le (k) : ε k ≤ 1 / 8 := by unfold ε; linarith only [alpha_le k]

lemma C₀_ge (k) : 1 ≤ C₀ k := by
  rw [C₀, le_div_iff₀ (alpha_pos k)]
  linarith only [alpha_le k]

lemma A_ge (k) : 1 ≤ A k := by
  rw [A, le_div_iff₀ (alpha_pos k)]
  linarith only [alpha_le k]

lemma A_scale (k) : alpha k * A k = 100000 := mul_div_cancel₀ _ (alpha_pos k).ne'

lemma C₀_scale (k) : alpha k * C₀ k = 8 := mul_div_cancel₀ _ (alpha_pos k).ne'

lemma a_pos (k) : 0 < a k := lt_min (by norm_num)
  (div_pos (eps_pos k) (mul_pos (by norm_num) (C₀_pos k)))

lemma a_le (k) : a k ≤ 1 / 100 :=
  (min_le_left _ _).trans (by norm_num : (1 : ℝ) / 200 ≤ 1 / 100)

lemma c₀_pos (k) : 0 < c₀ k := by
  have := a_pos k
  unfold c₀
  positivity

lemma slope (k) : 1000 * a k * C₀ k ≤ ε k := by
  have h : a k ≤ ε k / (2000 * C₀ k) := min_le_right _ _
  rw [le_div_iff₀ (mul_pos (by norm_num) (C₀_pos k))] at h
  linarith only [h, eps_pos k]

/-- Numerical part of the actual probe success lower bound. -/
def q (k : ℕ) :=
  prob k * prob k / 2 * (1 / (2 : ℝ) ^ (⌈64 * C₀ k / ε k⌉₊ + 2))

/-- The coefficient of (13) is independent of the later block parameter. -/
def coefficient (k K : ℕ) (M J : ℝ) :=
  Table.coefficient K (a k / 100) (1 / (a k * q k * (9 / 10))) M J

/-- Choose the dyadic step fine enough for the transfer argument. -/
lemma step (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ K, C₀ k * width K ≤ b / 1000 := by
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (C₀ k * 32000 / b)
    (by norm_num : (1 : ℝ) < 2)
  refine ⟨K, ?_⟩
  rw [div_lt_iff₀ hb] at hK
  rw [width, decay, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (scale_pos K)]
  unfold scale
  linarith only [hK]

end Calibration

open Calibration

/-- Quantitative choices after `θ` is known. The graph and the test
lists are deliberately absent from the type. -/
structure Parameters (k : ℕ) (θ : ℝ) where
  κ : ℝ
  b : ℝ
  K : ℕ
  J : ℝ
  M : ℝ
  H : ℝ
  τ : ℝ
  cap : ℝ
  m : ℕ
  theta : 0 < θ
  budget : 0 < κ
  slack : κ ≤ 1
  suffix : κ ≤ c₀ k * θ / 100
  b_pos : 0 < b
  small_b : b ≤ 1 / 1000000
  transfer : 1000 * b ≤ κ
  tiny_b : b < c₀ k / 1000
  fit : C₀ k * width K ≤ b / 1000
  J_ge : 1 ≤ J
  room : 100000 * A k ≤ J * width K
  margin : 100000 * A k ≤ J * b
  M_ge : 100 * J ≤ M
  H_ge : 100 ≤ H
  absorb : 2 * coefficient k K M J ≤ H
  positive : 0 < τ
  tiny : τ ≤ b / 1000
  rate : 0 < cap
  slow : 768 * cap ≤ τ * b
  small : 2 * cap * coefficient k K M J ≤ τ
  band : M < 2 ^ m
  last : cap * (H + m) ≤ 1 / 4

namespace Parameters

/-- Choose the last three bounds simultaneously, using `H` to dominate
twice the record coefficient even if that coefficient is small. -/
lemma slow_rate {τ b H : ℝ} (ht : 0 < τ) (hb : 0 < b) (hh : 0 < H) (m : ℕ) :
    ∃ r : ℝ, 0 < r ∧ 768 * r ≤ τ * b ∧ r * H ≤ τ ∧ r * (H + m) ≤ 1 / 4 := by
  let r := min (τ * b / 768) (min (τ / H) ((1 / 4) / (H + m)))
  have h : r ≤ τ * b / 768 := min_le_left _ _
  have h' : r ≤ min (τ / H) ((1 / 4) / (H + m)) := min_le_right _ _
  refine ⟨r, by unfold r; positivity, ?_, ?_, ?_⟩
  · linarith only [h]
  · exact (le_div_iff₀ hh).mp (h'.trans (min_le_left _ _))
  · exact (le_div_iff₀ (by positivity : 0 < H + (m : ℝ))).mp (h'.trans (min_le_right _ _))

theorem exists_uniform (k : ℕ) {θ : ℝ} (ht : 0 < θ) : Nonempty (Parameters k θ) := by
  have hc := c₀_pos k
  let κ := min 1 (c₀ k * θ / 100)
  have hκ : 0 < κ := by unfold κ; positivity
  let b := min (1 / 1000000 : ℝ) (min (κ / 1000) (c₀ k / 2000))
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨K, fit⟩ := step k hb
  let J := max 1 (max (100000 * A k / width K) (100000 * A k / b))
  let M := 100 * J
  obtain ⟨m, band⟩ := pow_unbounded_of_one_lt M (by norm_num : (1 : ℝ) < 2)
  let H := max 100 (2 * coefficient k K M J)
  have hH : 100 ≤ H := le_max_left _ _
  have absorb : 2 * coefficient k K M J ≤ H := le_max_right _ _
  let τ := b / 1000
  have hτ : 0 < τ := by unfold τ; positivity
  obtain ⟨cap, hp, slow, hcH, last⟩ :=
    slow_rate hτ hb (by linarith only [hH] : 0 < H) m
  refine ⟨⟨κ,b,K,J,M,H,τ,cap,m, ht,hκ,min_le_left _ _,min_le_right _ _,hb,
    min_le_left _ _,?_,?_,fit,le_max_left _ _,?_,?_,le_rfl,hH,absorb,hτ,le_rfl,hp,
    slow,?_,band,last⟩⟩
  · have h : b ≤ κ / 1000 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [h]
  · have h : b ≤ c₀ k / 2000 := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [h, hc]
  · exact (div_le_iff₀ (width_pos K)).mp ((le_max_left _ _).trans (le_max_right _ _))
  · exact (div_le_iff₀ hb).mp ((le_max_right _ _).trans (le_max_right _ _))
  · linarith only [mul_le_mul_of_nonneg_left absorb hp.le, hcH]

variable {k : ℕ} {θ : ℝ} (P : Parameters k θ)

lemma tol : P.τ ≤ 1 / 1000 := by linarith only [P.tiny, P.small_b]
lemma tiny_κ : P.τ ≤ P.κ / 1000 := by linarith only [P.tiny, P.transfer, P.b_pos]
lemma transfer_le : 4 * P.b ≤ P.κ := by linarith only [P.transfer, P.b_pos]
lemma fit_le : C₀ k * width P.K ≤ P.b / 20 := by linarith only [P.b_pos, P.fit]
lemma payment : 100 * A k ≤ P.J * width P.K := by linarith only [P.room, A_pos k]
lemma M_one : 1 ≤ P.M := by linarith only [P.M_ge, P.J_ge]
lemma H_pos : 0 < P.H := by linarith only [P.H_ge]

end Parameters

#print axioms C₀_pos
#print axioms A_pos
#print axioms eps_pos
#print axioms eps_le
#print axioms C₀_ge
#print axioms A_ge
#print axioms A_scale
#print axioms C₀_scale
#print axioms a_pos
#print axioms a_le
#print axioms c₀_pos
#print axioms slope
#print axioms step
#print axioms Parameters.slow_rate
#print axioms Parameters.exists_uniform
#print axioms Parameters.tol
#print axioms Parameters.tiny_κ
#print axioms Parameters.transfer_le
#print axioms Parameters.fit_le
#print axioms Parameters.payment
#print axioms Parameters.M_one
#print axioms Parameters.H_pos

end GNRS.Changing
