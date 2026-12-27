import Proofs.Combinatorics.GNRSProblem

/-!
# Directed distances after changing edge lengths

For §§7–8 of `Research/GNRSChangingLengths.md`, assign zero cost on an
uphill edge and twice its new length on the reverse edge. We use the
infimum of walk costs from `GNRS.Problem` also for this asymmetric
nonnegative cost. The finite minimization lemma `GNRS.Signed.has_min`
still applies when some walks cost zero. No symmetry of the resulting
directed distance is asserted.
-/

noncomputable section
namespace GNRS.Trace.Network
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {h : V → ℝ} {m : V → V → ℝ} {x y : V}

/-- Integrated cost of `ν(ds − dh)` on an edge where the original tight
height is strictly increasing or strictly decreasing. -/
def directed (h : V → ℝ) (m : V → V → ℝ) (v w : V) : ℝ :=
  if h v < h w then 0 else 2 * m v w

lemma directed_up (hu : h x < h y) : directed h m x y = 0 := ite_eq_left hu

lemma directed_back (hu : h x < h y) (hm : Problem.Lengths G m) (e : G.Adj x y) :
    directed h m y x = 2 * m x y := by
  rw [directed, ite_eq_right hu.not_gt, hm.symm y x e.symm]

lemma directed_nonneg (hm : Problem.Lengths G m) (h : V → ℝ) (e : G.Adj x y) :
    0 ≤ directed h m x y := by
  unfold directed
  split
  · exact le_rfl
  · exact mul_nonneg (by norm_num) (hm.pos _ _ e).le

lemma directed_cost_nonneg (hm : Problem.Lengths G m) (h : V → ℝ) (p : G.Walk x y) :
    0 ≤ Signed.cost (directed h m) p := by
  induction p with
  | nil => exact le_rfl
  | cons e _ ih => exact add_nonneg (directed_nonneg hm _ e) ih

variable [Fintype V] (gc : G.Connected) (hm : Problem.Lengths G m)
include gc hm

/-- A directed shortest walk exists even though ascent is free. -/
theorem directed_shortest (h : V → ℝ) (x y : V) :
    ∃ p : G.Walk x y, Signed.Minimizes (directed h m) p :=
  Signed.has_min gc _ (fun r => directed_cost_nonneg hm h r.walk) x y

theorem directed_dist_le (h : V → ℝ) (p : G.Walk x y) :
    Problem.distance G (directed h m) x y ≤ Signed.cost (directed h m) p := by
  obtain ⟨q, hq⟩ := directed_shortest gc hm h x y
  exact (Problem.distance_eq hq).le.trans (hq p)

theorem directed_dist_nonneg (h : V → ℝ) (x y : V) :
    0 ≤ Problem.distance G (directed h m) x y := by
  obtain ⟨p, hp⟩ := directed_shortest gc hm h x y
  exact (directed_cost_nonneg hm h p).trans_eq (Problem.distance_eq hp).symm

theorem directed_dist_self (h : V → ℝ) (x : V) :
    Problem.distance G (directed h m) x x = 0 :=
  le_antisymm (directed_dist_le gc hm h .nil) (directed_dist_nonneg gc hm h x x)

theorem directed_dist_edge (h : V → ℝ) (e : G.Adj x y) :
    Problem.distance G (directed h m) x y ≤ directed h m x y := by
  simpa only [Signed.cost_cons, Signed.cost_nil, add_zero] using
    directed_dist_le gc hm h (.cons e .nil)

theorem directed_dist_up (e : G.Adj x y) (hu : h x < h y) :
    Problem.distance G (directed h m) x y = 0 :=
  le_antisymm ((directed_dist_edge gc hm h e).trans_eq (directed_up hu))
    (directed_dist_nonneg gc hm h x y)

theorem directed_dist_back (e : G.Adj x y) (hu : h x < h y) :
    Problem.distance G (directed h m) y x ≤ 2 * m x y :=
  (directed_dist_edge gc hm h e.symm).trans_eq (directed_back hu hm e)

/-- Concatenation gives the ordered triangle inequality. -/
theorem directed_triangle (h : V → ℝ) (x y z : V) :
    Problem.distance G (directed h m) x z ≤
      Problem.distance G (directed h m) x y + Problem.distance G (directed h m) y z := by
  obtain ⟨p, hp⟩ := directed_shortest gc hm h x y
  obtain ⟨q, hq⟩ := directed_shortest gc hm h y z
  rw [Problem.distance_eq hp, Problem.distance_eq hq, ← Signed.cost_append]
  exact directed_dist_le gc hm h _

#print axioms directed_up
#print axioms directed_back
#print axioms directed_nonneg
#print axioms directed_cost_nonneg
#print axioms directed_shortest
#print axioms directed_dist_le
#print axioms directed_dist_nonneg
#print axioms directed_dist_self
#print axioms directed_dist_edge
#print axioms directed_dist_up
#print axioms directed_dist_back
#print axioms directed_triangle

end GNRS.Trace.Network
