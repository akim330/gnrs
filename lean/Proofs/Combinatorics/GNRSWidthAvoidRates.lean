import Proofs.Combinatorics.GNRSWidthAvoidEngine
import Proofs.Combinatorics.GNRSWidthAvoidSeparator

/-!
# Retirement constants for the separator law

In `sub:widthsep` of `Papers/gnrs-article.tex` a launch comparison
on its own station spends no displacement. A later test observes a
column in the retirement station. Charge its displacement once before
normalization by the slot count, and once using the upper estimate for
the averaged law. Both are controlled by a single maximum.
-/

noncomputable section
namespace GNRS.Width.Avoid
open Chop

/-- The own-station test succeeds with probability at least one half. -/
def initial (N : ℕ) (δ : ℝ) : ℝ := δ / (4 * N)

/-- Geometric threshold `K₀` in the reservation rule. -/
def threshold (k N : ℕ) (δ : ℝ) := 1 + (1 + upper k) / initial N δ

/-- Loss in transferring a later test from the proxy back to the endpoint. -/
def gapLoss (k N : ℕ) (δ : ℝ) :=
  max 1 (4*(N:ℝ)*(upper k + 2) / (prob (k+1)*δ))

variable {k N : ℕ} {δ t d e z : ℝ}

theorem initial_pos (hn : 0 < N) (hd : 0 < δ) : 0 < initial N δ := by
  unfold initial
  positivity

theorem upper_one (k : ℕ) : 1 ≤ upper k := by
  unfold upper
  linarith only [cover_pos k]

theorem threshold_one (k : ℕ) (hn : 0 < N) (hd : 0 < δ) : 1 ≤ threshold k N δ :=
  le_add_of_nonneg_right (div_nonneg (add_nonneg zero_le_one (upper_pos k).le)
    (initial_pos hn hd).le)

theorem gapLoss_one (k N : ℕ) (δ : ℝ) : 1 ≤ gapLoss k N δ := le_max_left _ _

theorem initial_bound (lo : (1/2 * (δ*d/2) - 0) / (N:ℝ) ≤ e) :
    initial N δ * d ≤ e := by
  unfold initial
  exact le_trans (le_of_eq (by ring)) lo

/-- Rearrange the two retirement inequalities, using only `1 ≤ N`. -/
theorem gap_bound (hn : 0 < N) (hd : 0 < δ) (nn : 0 ≤ d)
    (lo : (prob (k+1) * (1/2) * (δ*t/2) - d) / (N:ℝ) ≤ z)
    (hi : z ≤ upper k * d + e) : t ≤ gapLoss k N δ * max e d := by
  let m := max e d
  have pos : 0 < (N:ℝ) := by exact_mod_cast hn
  have one : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have a : e ≤ m := le_max_left _ _
  have b : d ≤ m := le_max_right _ _
  have c : d ≤ (N:ℝ)*m := b.trans (le_mul_of_one_le_left (nn.trans b) one)
  have zm : z ≤ upper k*m + m :=
    hi.trans (add_le_add (mul_le_mul_of_nonneg_left b (upper_pos k).le) a)
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (le_max_right 1 (4*(N:ℝ)*(upper k + 2) / (prob (k+1)*δ))) (nn.trans b))
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos (prob_pos _) hd)]
  linarith only [(div_le_iff₀ pos).mp lo, mul_le_mul_of_nonneg_left zm pos.le,c]

#print axioms initial_pos
#print axioms upper_one
#print axioms threshold_one
#print axioms gapLoss_one
#print axioms initial_bound
#print axioms gap_bound

end GNRS.Width.Avoid
