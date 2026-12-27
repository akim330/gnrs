import Proofs.Combinatorics.GNRSDrawAffine
import Proofs.Combinatorics.GNRSDrawPadded
import Proofs.Combinatorics.GNRSLocalPicked

/-!
# The function law for selected demands

See §6.4 (`sub:selected`) and `eq:edge` in `Papers/gnrs-article.tex`.

This proves the estimates of §11 of `Research/GNRSChangingLengths.md`.
The support at each scale has cutoff one, hence is active at *every*
shift. Apply the existing edge budget (19) at shift zero. The fresh
signs are centered already. The sum is symmetric and its lower bound
survives every fixed offset, so adding the prescribed height gives the
required law directly.
-/

noncomputable section
namespace GNRS

namespace Shifts

lemma bound_pos {r : ℝ} (hr : 0 < r) : 0 < bound r :=
  mul_pos (Real.exp_pos _) (inv_pos.mpr (sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hr))))

/-- Every translated unit lattice hits every half-open interval of
length one, also when an endpoint lies on the lattice. -/
lemma hit_full (L : Finset ℕ) (ψ : ℕ → ℝ) (θ : ℝ) {j : ℕ} (h : ψ j = 1) :
    hit L ψ θ j := by
  rw [hit_iff]
  refine ⟨⌈start L ψ j - θ⌉, ?_, ?_⟩
  · linarith only [Int.le_ceil (start L ψ j - θ)]
  · linarith only [h, Int.ceil_lt_add_one (start L ψ j - θ)]

end Shifts

namespace Changing.Picked
open SimpleGraph Problem Trace RecordBlocks Windows.SelectedCenters Finset

variable {X Λ Ω Ψ ι V : Type*} [MetricSpace X] {G : SimpleGraph V}
  [DecidableEq ι] [Fintype ι] {D : Setup X Λ Ω Ψ ι}
  (A : Picked D) (N : Network X V G) [Fintype V]
  (gc : G.Connected) (hg : Geodesic N.Piece) {k : ℕ}

/-- The edge constant is the one multiplying the original length in
(19). The factor of two comes from the signed cells. -/
def selectedFactor (k : ℕ) (b K : ℝ) :=
  (2 * K)⁻¹ * (Chop.prob k * Chop.alpha k * b / 32)

lemma selectedFactor_pos (k : ℕ) {b K : ℝ} (hb : 0 < b) (hK : 0 < K) :
    0 < selectedFactor k b K := by
  have hp := Chop.prob_pos k
  have ha := Chop.alpha_pos k
  unfold selectedFactor
  positivity

include gc hg

/-- A diameter-sized step in the shortened metric is still within the
full cutoff radius in the original metric. -/
lemma selected_near (tiny : A.τ ≤ D.b / 1000) {j : ℕ} {v x : V}
    (h : distance G (A.length N j) v x ≤ D.b * scale j / 16) :
    dist (N.pt v) (N.pt x) ≤ D.b * scale j := by
  have eq := (le_div_iff₀ (by linarith only [A.tol] : 0 < 1 - A.τ)).mp
    (A.estimate N gc hg j v x)
  rw [exact_dist N hg] at eq
  have hd : 0 ≤ dist (N.pt v) (N.pt x) := dist_nonneg
  linarith only [eq, h, mul_le_mul_of_nonneg_right A.tol hd,
    mul_le_mul_of_nonneg_right tiny (scale_pos j).le, mul_pos D.b_pos (scale_pos j)]

/-- Consequently the support of a sign process lies in the active
set at any one prescribed shift. -/
lemma selected_active (tiny : A.τ ≤ D.b / 1000) (θ : ℝ) {j : ℕ} {v x : V}
    (hx : N.pt x ∈ A.centers j) (h : distance G (A.length N j) v x ≤ D.b * scale j / 16) :
    Shifts.active D.levels A.centers D.b θ (N.pt v) j := by
  apply Shifts.hit_full
  have hd := (Metric.infDist_le_dist_of_mem hx).trans (A.selected_near N gc hg tiny h)
  have ht := (div_le_one (mul_pos D.b_pos (scale_pos j))).mpr hd
  have he : 1 ≤ 2 - Metric.infDist (N.pt v) (A.centers j) / (D.b * scale j) := by
    linarith only [ht]
  change cutoff A.centers D.b j (N.pt v) = 1
  rw [Windows.SelectedCenters.cutoff, ite_eq_left (show (A.centers j).Nonempty from ⟨_, hx⟩),
    min_eq_right he, max_eq_left zero_le_one]

/-- For one selected scale, use all partition pieces containing a
selected first endpoint. Each such demand leaves its own piece since
the original length is at least the scale. -/
theorem selected_level (ex : ¬ Minor (⊤ : SimpleGraph (Fin k)) G)
    (small : D.b ≤ 1 / 1000000) (tiny : A.τ ≤ D.b / 1000) (j : ℕ) :
    ∃ P : Draw V, (∀ v, P.mean v = 0) ∧
      (∀ v z r, P.f r v - P.f r z ≤
        if Shifts.active D.levels A.centers D.b 0 (N.pt v) j ∨
            Shifts.active D.levels A.centers D.b 0 (N.pt z) j then
          2 * distance G (A.length N j) v z else 0) ∧
      ∀ x y, N.pt x ∈ A.centers j → scale j ≤ dist (N.pt x) (N.pt y) →
        dist (N.pt x) (N.pt y) ≤ 2 * scale j →
        P.Gain x y (Chop.prob k * Chop.alpha k * D.b / 32 * dist (N.pt x) (N.pt y)) := by
  have hs := scale_pos j
  have hd : 0 < D.b * scale j / 16 := div_pos (mul_pos D.b_pos hs) (by norm_num)
  obtain ⟨P, hm, hl, ho, hp⟩ := Draw.metric_signs gc (A.lengths N j) ex
    {v | N.pt v ∈ A.centers j} hd
  have off : ∀ v, ¬ Shifts.active D.levels A.centers D.b 0 (N.pt v) j → ∀ r, P.f r v = 0 := by
    intro v hv
    apply ho v
    exact fun x hx => lt_of_not_ge fun h => hv (A.selected_active N gc hg tiny 0 hx h)
  refine ⟨P, hm, ?_, ?_⟩
  · intro v z r
    split
    · exact (le_abs_self _).trans (hl v z r)
    · rename_i no
      rw [off v (not_or.mp no).1, off z (not_or.mp no).2, sub_self]
  · intro x y hx hlo hhi
    have hxy : D.b * scale j / 16 < distance G (A.length N j) x y := by
      apply lt_of_not_ge
      intro h
      linarith only [A.selected_near N gc hg tiny h, hlo,
        mul_le_mul_of_nonneg_right small hs.le, hs]
    apply (hp x hx y hxy).mono
    have hf := mul_pos (mul_pos (Chop.prob_pos k) (Chop.alpha_pos k)) D.b_pos
    linarith only [mul_le_mul_of_nonneg_left hhi hf.le]

/-- One law for all selected demands, with the unshifted instance of
(19) as the only edge budget. The conclusion applies even if some of
the selected center sets of the ambient space are not vertices. -/
theorem selected_law (ex : ¬ Minor (⊤ : SimpleGraph (Fin k)) G)
    (small : D.b ≤ 1 / 1000000) (tiny : A.τ ≤ D.b / 1000) (K : ℝ) (hK : 0 < K)
    (budget : ∀ v z, G.Adj v z →
      (∑ j ∈ D.levels with Shifts.active D.levels A.centers D.b 0 (N.pt v) j ∨
        Shifts.active D.levels A.centers D.b 0 (N.pt z) j, distance G (A.length N j) v z) ≤
          K * N.len v z) :
    ∃ Q : Draw V, (∀ v, Q.mean v = N.height v) ∧
      (∀ v z, G.Adj v z → N.height v < N.height z → ∀ r, Q.f r v ≤ Q.f r z) ∧
      ∀ j ∈ D.levels, ∀ x y, N.pt x ∈ A.centers j →
        scale j ≤ dist (N.pt x) (N.pt y) → dist (N.pt x) (N.pt y) ≤ 2 * scale j →
        Q.Gain x y (selectedFactor k D.b K * dist (N.pt x) (N.pt y)) := by
  choose P hm hs hgain0 using A.selected_level N gc hg ex small tiny
  let d (j : ℕ) (v z : V) :=
    if Shifts.active D.levels A.centers D.b 0 (N.pt v) j ∨
        Shifts.active D.levels A.centers D.b 0 (N.pt z) j then
      2 * distance G (A.length N j) v z else 0
  have hbudget : ∀ v z, G.Adj v z → N.height v < N.height z →
      (2 * K)⁻¹ * ∑ j ∈ D.levels, d j v z ≤ N.height z - N.height v := by
    intro v z e up
    apply (inv_mul_le_iff₀ (by positivity : 0 < 2 * K)).mpr
    have h := budget v z e
    have he : N.len v z = N.height z - N.height v :=
      (N.tight _ _ e).trans (abs_of_pos (sub_pos.mpr up))
    unfold d
    rw [← sum_filter, ← mul_sum, ← he, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  obtain ⟨Q, hmean, hup, hgain⟩ := Draw.ascend G N.height D.levels P d
    (show 0 < (2 * K)⁻¹ by positivity) (fun j _ => hm j)
    (fun j _ v z _ _ => hs j v z) hbudget
  refine ⟨Q, hmean, hup, ?_⟩
  intro j hj x y hx hlo hhi
  unfold selectedFactor
  rw [mul_assoc]
  exact hgain j hj _ _ _ (hgain0 j x y hx hlo hhi)

#print axioms Shifts.bound_pos
#print axioms Shifts.hit_full
#print axioms selectedFactor_pos
#print axioms selected_near
#print axioms selected_active
#print axioms selected_level
#print axioms selected_law

end Changing.Picked
end GNRS
