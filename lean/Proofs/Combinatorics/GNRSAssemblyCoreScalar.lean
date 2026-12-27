import Proofs.Combinatorics.GNRSDraw
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# A centered scalar on one core

The local random scalar in §7 of `Papers/gnrs-article.tex` is written
`u + Y`, where `u` is the mean of slots chosen at the input adhesion.
The external metric is the final graph metric. The edge predicate uses
the restored piece graph. Only the centered perturbation `Y` must vanish
on the anchors. Both flatness and variation are tested before any lifting.
-/

noncomputable section
namespace GNRS.Assembly.Core
open Finset

variable {V W : Type*}

/-- The data required of the single-bag construction. The map `f` locates
piece vertices in the final graph, `Q` contains the input, `D` bounds
the diameter, `δ` controls flatness, `α` is the padding radius factor
and `η` is the uniform lower factor before passing the law. -/
structure Scalar [PseudoMetricSpace V] (H : SimpleGraph W) (f : W → V) (Q : Set V)
    (u : V → ℝ) (D δ α η : ℝ) (Y : Draw V) : Prop where
  /-- The random scalar has pointwise mean `u`. -/
  centered : ∀ x, Y.mean x = 0
  /-- Every outcome has the exact specified values at the anchors. -/
  vanish : ∀ i, ∀ x ∈ Q, Y.f i x = 0
  /-- A bound for the common sweep cutoff. -/
  bound : ∀ i x, |Y.f i x| ≤ D
  /-- Equation `eq:flat` on every restored edge. -/
  flat : ∀ x y, H.Adj x y →
    (∑ i, Y.w i * |(u (f x) + Y.f i (f x)) - (u (f y) + Y.f i (f y))|) ≤
      max |u (f x) - u (f y)| (2 * δ * dist (f x) (f y))
  /-- Variation at every short pair far from the anchors, in the same law. -/
  gain : ∀ x y : W, 0 < dist (f x) (f y) →
    dist (f x) (f y) ≤ α/576 * Metric.infDist (f y) Q →
      η * dist (f x) (f y) ≤ Y.variation (f x) (f y)

/-- Number of scalar slots at a piece. There are at most `k!` orders
and the chosen order must occur at least `2 * 2^k` times. -/
def size (k : ℕ) : ℕ := Nat.factorial k * (2 * 2^k - 1) + 1

/-- Allowed slope for the perturbations assigned to a child. -/
def slope (k : ℕ) : ℝ := 1 / (16 * (size k : ℝ))

/-- Flatness parameter chosen before the graph or its weighting. -/
def delta (k : ℕ) : ℝ := slope k / 128

/-- One random sweep has weight `1 / size k`. Centering costs at
most a factor two when recovering variation from its one-masses. -/
def factor (k : ℕ) (η : ℝ) : ℝ := η / (2 * (size k : ℝ))

lemma size_pos (k : ℕ) : 0 < size k := Nat.succ_pos _

lemma slope_pos (k : ℕ) : 0 < slope k := by
  have := size_pos k
  unfold slope
  positivity

lemma delta_pos (k : ℕ) : 0 < delta k := div_pos (slope_pos k) (by norm_num)

lemma delta_le (k : ℕ) : delta k ≤ 1 / 16 := by
  have h : (1 : ℝ) ≤ size k := by exact_mod_cast size_pos k
  have bound : slope k ≤ 1 / 16 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith only [h]
  unfold delta
  linarith only [bound]

lemma factor_pos (k : ℕ) {η : ℝ} (hη : 0 < η) : 0 < factor k η := by
  have := size_pos k
  unfold factor
  positivity

#print axioms Scalar
#print axioms size_pos
#print axioms slope_pos
#print axioms delta_pos
#print axioms delta_le
#print axioms factor_pos
end GNRS.Assembly.Core
