import Proofs.Combinatorics.GNRSChopModel

/-!
# Diameter after chopping

A path with short edges crossing a wide interval of ambient distances
from a point supplies as many separated marks as needed in the clique
argument. No lower bound on edge lengths enters the diameter estimate.
-/

noncomputable section
namespace GNRS.Chop
open SimpleGraph

variable {V : Type*} [MetricSpace V] {G : SimpleGraph V} {U W : Set V}
  {a r : ℝ} {n : ℕ} {x y z : V}

lemma Trip.mark {l : ℝ} (p : Trip G W y z l) (short : Short G r) (hr : 0 < r)
    (hy : dist x y ≤ a) (hz : a ≤ dist x z) :
    ∃ v ∈ W, a ≤ dist x v ∧ dist x v ≤ a + r := by
  induction p with
  | @stay v h => exact ⟨v, h, hz, by linarith only [hy, hr]⟩
  | @step u v w _ _ e p ih =>
    rcases le_total a (dist x v) with h | h
    · exact ⟨v, p.src, h, by linarith only [dist_triangle x u v, hy, short _ _ e]⟩
    · exact ih h hz

/-- One convenient quadratic bound. -/
def factor (n : ℕ) : ℝ := (n + 1 : ℝ) * (24 * n + 24)

theorem factor_ge (n : ℕ) : 24 ≤ factor n := by
  unfold factor
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- Consecutive target distances differ by more than the sum of the
required separation and the possible overshoot of one edge. -/
theorem marks {l : ℝ} (p : Trip G W x y l) (short : Short G r) (hr : 0 < r)
    (h : factor n * r < dist x y) :
    ∃ m : Fin n → V, (∀ i, m i ∈ W) ∧ ∀ i j, i ≠ j → 24 * n * r < dist (m i) (m j) := by
  let d := (24 * n + 24 : ℝ) * r
  have hd : 0 < d := by unfold d; positivity
  have he : (n + 1 : ℝ) * d < dist x y := by
    rw [show (n + 1 : ℝ) * d = factor n * r by unfold d factor; ring]
    exact h
  have step (i : Fin n) : i.val * d ≤ dist x y := by
    refine (mul_le_mul_of_nonneg_right ?_ hd.le).trans he.le
    exact (Nat.cast_lt.mpr i.isLt).le.trans (le_add_of_nonneg_right zero_le_one)
  choose m hm hlo hhi using fun (i : Fin n) => p.mark short hr
    (by rw [dist_self]; positivity : dist x x ≤ i.val * d) (step i)
  refine ⟨m, hm, ?_⟩
  have ordered (i j : Fin n) (hij : i < j) : 24 * n * r < dist (m i) (m j) := by
    have gap : (i.val + 1 : ℝ) ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hij
    have g := mul_le_mul_of_nonneg_right gap hd.le
    have de : d = 24 * n * r + 24 * r := by unfold d; ring
    linarith only [g, de, hr, hhi i, hlo j, dist_triangle x (m i) (m j)]
  intro i j hne
  rcases hne.lt_or_gt with hij | hji
  · exact ordered i j hij
  · rw [dist_comm]
    exact ordered j i hji

theorem Steps.diameter (p : Steps G r n U W) (short : Short G r) (hr : 0 < r)
    (ex : ¬ Problem.Minor (⊤ : SimpleGraph (Fin n)) G)
    (hc : (G.induce W).Connected) (hx : x ∈ W) (hy : y ∈ W) :
    dist x y ≤ factor n * r := by
  by_contra! h
  obtain ⟨_, q⟩ := trip_of_connected hc hx hy
  obtain ⟨m, hm, apart⟩ := marks q short hr h
  have wide : Wide W r :=
    ⟨x, hx, y, hy, by linarith only [h, mul_le_mul_of_nonneg_right (factor_ge n) hr.le, hr]⟩
  have acc : Access G U U r := fun _ hv => ⟨_, hv, 0, hr.le, .stay hv⟩
  obtain ⟨M⟩ := p.make_model short hr wide acc m hm apart
  exact ex M.minor

#print axioms Trip.mark
#print axioms factor_ge
#print axioms marks
#print axioms Steps.diameter

end GNRS.Chop
