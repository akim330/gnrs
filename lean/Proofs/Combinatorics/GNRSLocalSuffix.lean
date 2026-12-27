import Proofs.Combinatorics.GNRSLocalMetric
import Proofs.Combinatorics.GNRSRealWitness
import Proofs.Combinatorics.GNRSRealNetwork

/-!
# The suffix estimate for the changed height

Transfer (3) to (S) as in §8 of `Research/GNRSChangingLengths.md`.
The strict potential can cost at most three times the original length on
any suffix. The choice `δ = a / 8` therefore leaves enough of the original
length penalty for (S). We prove the estimate for every visit to a vertex
and for every interior position of the changed geometric path.
-/

noncomputable section
namespace GNRS.Trace
open SimpleGraph Problem

variable {V ι : Type*} {G : SimpleGraph V} {I : Finset ι} {v w : V}

/-- On a tight network the vertex test already gives the whole geometric
test. On an uphill edge the larger deficit occurs at the far end, and on
a downhill edge it occurs at the near end. -/
theorem Network.suffix_tight {X : Type*} [MetricSpace X] (N : Network X V G)
    {a budget : ℝ} {p : G.Walk v w} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hv : ∀ {x : V} (q : G.Walk v x) (r : G.Walk x w), p = q.append r →
      a * Signed.cost N.len r + N.height x - N.height w ≤ budget) :
    N.SuffixBound p N.h a budget := by
  refine ⟨hv, ?_⟩
  intro x y q e r he t ht
  have hs := N.slope _ _ e t ht
  change N.h (N.path x y t) - N.height x = if N.height x < N.height y then t else -t at hs
  change a * (N.len x y - t + Signed.cost N.len r) + N.h (N.path x y t) - N.height w ≤ budget
  split at hs
  · rename_i up
    have hy := hv (q.concat e) r (by
      rw [Walk.concat_eq_append, ← Walk.append_assoc, Walk.cons_nil_append, he])
    have hl : N.len x y = N.height y - N.height x := by
      exact (N.tight _ _ e).trans (abs_of_pos (sub_pos.mpr up))
    linarith only [hy, hs, hl, mul_le_mul_of_nonneg_right ha' (sub_nonneg.mpr ht.2)]
  · have hx := hv q _ he
    rw [Signed.cost_cons] at hx
    linarith only [hx, hs, ht.1, mul_nonneg ha ht.1]

namespace Patch
variable (A : Patch G I) {κ θ : ℝ} {i : ι}

/-- The one-sided drift estimate suffices since a suffix has a
distinguished orientation. -/
lemma P_edge (e : G.Adj v w) : A.P v - A.P w ≤ 3 * A.len v w := by
  by_cases up : A.h v < A.h w
  · linarith only [(A.inc v w e up).1, A.pos v w e]
  · have h := (A.inc w v e.symm (A.toTight.down e up)).2.2
    rw [A.hm.symm _ _ e.symm] at h
    linarith only [h, A.short v w e, A.pos v w e]

/-- Sum the edge inequalities in walking order. -/
lemma P_drift (r : G.Walk v w) : A.P v - A.P w ≤ 3 * Signed.cost A.len r := by
  induction r with
  | nil => simp only [Signed.cost_nil, sub_self, mul_zero, le_refl]
  | cons e r ih =>
    rw [Signed.cost_cons]
    linarith only [A.P_edge e, ih]

variable [Fintype V]

/-- Exact loss of the envelope comparison and strict potential on one
specified suffix, before using the parameter inequalities. -/
theorem suffix_drift (hi : i ∈ I) (r : G.Walk v (A.x i))
    (h : A.a * Signed.cost A.len r + A.u v - A.u (A.x i) ≤ κ * A.size i) :
    A.U v - A.U (A.x i) ≤
      ((κ + 2 * A.τ) * A.size i - (A.a - 3 * A.δ) * Signed.cost A.len r) / 8 := by
  unfold U
  linarith only [A.envelope_le v, A.center_le hi, h,
    mul_le_mul_of_nonneg_left (A.P_drift r) A.δ_pos.le]

/-- Pay the constant loss from the marked distance lower bound. -/
lemma budget_le (hi : i ∈ I) (hθ : 0 ≤ θ) (hκ : 0 ≤ κ)
    (small : κ ≤ A.c₀ * θ / 100) (tiny : A.τ ≤ κ / 1000) :
    (κ + 2 * A.τ) * A.size i / 8 ≤ θ * distance G A.ell (A.x i) (A.y i) := by
  have hs := A.size_nonneg i
  linarith only [mul_le_mul_of_nonneg_right small hs, mul_le_mul_of_nonneg_right tiny hs,
    mul_nonneg hκ hs, mul_le_mul_of_nonneg_left (A.marked_lower hi) hθ]

/-- Condition (S) for one suffix. Shrinking the edge lengths can only
decrease the remaining length charged to this visit. -/
theorem suffix (hi : i ∈ I) (hθ : 0 ≤ θ) (hκ : 0 ≤ κ)
    (small : κ ≤ A.c₀ * θ / 100) (tiny : A.τ ≤ κ / 1000)
    (r : G.Walk v (A.x i))
    (h : A.a * Signed.cost A.len r + A.u v - A.u (A.x i) ≤ κ * A.size i) :
    A.a / 16 * Signed.cost A.ell r + A.U v - A.U (A.x i) ≤
      θ * distance G A.ell (A.x i) (A.y i) := by
  have hd := A.suffix_drift hi r h
  unfold δ at hd
  linarith only [hd, A.budget_le hi hθ hκ small tiny,
    mul_nonneg A.a_pos.le (A.lengths.cost_nonneg r),
    mul_le_mul_of_nonneg_left (A.cost_le r) A.a_pos.le]

/-- The same underlying walk in the new realization passes the full
geometric suffix test, including interior points of every edge. -/
theorem changed_suffix (hi : i ∈ I) (hθ : 0 ≤ θ) (hκ : 0 ≤ κ)
    (small : κ ≤ A.c₀ * θ / 100) (tiny : A.τ ≤ κ / 1000)
    {p : G.Walk v (A.x i)}
    (h : ∀ {z : V} (q : G.Walk v z) (r : G.Walk z (A.x i)), p = q.append r →
      A.a * Signed.cost A.len r + A.u z - A.u (A.x i) ≤ κ * A.size i) :
    A.changed.network.SuffixBound p A.changed.network.h (A.a / 16)
      (θ * distance G A.ell (A.x i) (A.y i)) := by
  apply Network.suffix_tight _ (by linarith only [A.a_pos]) (by linarith only [A.a_small])
  exact fun q r he => A.suffix hi hθ hκ small tiny r (h q r he)

#print axioms Network.suffix_tight
#print axioms P_edge
#print axioms P_drift
#print axioms suffix_drift
#print axioms budget_le
#print axioms suffix
#print axioms changed_suffix

end Patch
end GNRS.Trace
