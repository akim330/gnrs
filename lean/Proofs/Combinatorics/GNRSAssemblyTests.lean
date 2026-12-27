import Proofs.Combinatorics.GNRSAssemblyGrid

/-!
# From frozen threshold samples to both retirement tests

Use the common grid estimate of §8 of `Papers/gnrs-article.tex` twice.
At launch use all preparations and evaluate at the vertex being tested.
For an older launch use the padding event, compare at the leaf, and
transport the gap back to the nearest vertex of the retirement station.
The two resulting estimates concern one and the same averaged law.
-/

noncomputable section
namespace GNRS.Assembly.Schedule
open Metric

variable {V : Type*} [PseudoMetricSpace V] {k n N : ℕ} {π θ L : ℝ}

/-- For a fixed comparison, disintegrate the averaged cost at `y,z`
over the preparation and the independent uniform grid vector.
The station levels and both cutoff endpoints are tested for this
particular signed index. The choice of index can vary between tests. -/
def Samples (E : Law V) (k N : ℕ) (P : Finset V) (y x z : V) (r π : ℝ) : Prop :=
  ∃ (Ω I : Type) (_ : Fintype Ω) (_ : Fintype I) (_ : DecidableEq I)
    (p : Ω → ℝ) (padded : Finset Ω) (M : ℝ)
    (F : Ω → (I → Fin (8*k)) → V → ℝ) (D : Ω → (I → Fin (8*k)) → ℝ),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ π ≤ ∑ i ∈ padded, p i ∧
    (∀ i w, 0 ≤ D i w) ∧
    E.cost y z = (∑ i, p i * ((∑ w, D i w) / (Fintype.card (I → Fin (8*k)) : ℝ))) ∧
    (∀ i ∈ padded, ∀ v ∈ P, Steep k r (fun w => F i w x - F i w v)) ∧
    (∀ i w, r ≤ |F i w x - (-M)| ∧ r ≤ |F i w x - M|) ∧
    (∀ i w, |F i w x - F i w z| ≤ 2 * dist x z) ∧
    ∀ i w, ∃ b ∈ insert (-M) (insert M (P.image (F i w))),
      |F i w z - b| ≤ 2 * N * D i w

variable {E : Law V} {P : Finset V} {x y z : V}

/-- Conditioning is legitimate separately for each comparison, since
the cost identity in `Samples` always refers to the same law. -/
theorem Samples.bound {r : ℝ} (s : Samples E k N P y x z r π)
    (small : P.card ≤ k) (hk : 0 < k) (hr : 0 < r) :
    π * (r/2) ≤ 2 * N * E.cost y z + 2 * dist x z := by
  obtain ⟨Ω,I,_,_,_,p,S,M,F,D,pos,total,mass,nn,eq,slopes,ends,move,refresh⟩ := s
  rw [eq]
  exact average_refresh p pos total S mass P small hk x z hr dist_nonneg
    F N D nn slopes ends move refresh

/-- Weight of the threshold carried by one selected signed index,
including the scale factor on the perturbation. -/
def weight (N : ℕ) (L : ℝ) : ℝ := 1 / (2 * N * L)

/-- The launch average gives exactly `b₀ = w/(16k)`. -/
theorem Samples.launch {T : ℝ} (s : Samples E k N P y z z (T / (8 * k * L)) 1)
    (small : P.card ≤ k) (hk : 0 < k) (hN : 0 < N) (hL : 0 < L) (hT : 0 < T) :
    weight N L / (16*k) * T ≤ E.cost y z := by
  have h := s.bound small hk (by positivity)
  rw [one_mul, dist_self, mul_zero, add_zero] at h
  unfold weight
  field_simp at h ⊢
  linarith only [h]

/-- The nearest retirement vertex costs at most one extra ambient
distance in the disagreement law. Together with the scalar displacement
this gives the article's gap constant `6/(w π θ)`. -/
theorem Samples.gap {T : ℝ} (s : Samples E k N P y x z (θ*T/L) π)
    (small : P.card ≤ k) (hk : 0 < k) (hN : 0 < N) (hL : 0 < L) (hT : 0 < T)
    (hπ : 0 < π) (hθ : 0 < θ) (upper : ∀ u v, E.cost u v ≤ dist u v) :
    T ≤ 6 / (weight N L * π * θ) * max (E.cost y x) (dist x z) := by
  let m := max (E.cost y x) (dist x z)
  have paid : E.cost y z ≤ m + m := (E.triangle y x z).trans
    (add_le_add (le_max_left ..) ((upper x z).trans (le_max_right ..)))
  have n1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have travel : dist x z ≤ (N : ℝ) * m :=
    (le_max_right ..).trans (le_mul_of_one_le_left (le_max_of_le_right dist_nonneg) n1)
  have h : π * (θ*T/L/2) ≤ 6 * N * m := by
    apply (s.bound small hk (by positivity)).trans
    linarith only [travel,mul_le_mul_of_nonneg_left paid (Nat.cast_nonneg (α := ℝ) N)]
  change T ≤ 6 / (weight N L * π * θ) * m
  unfold weight
  field_simp at h ⊢
  linarith only [h]

#print axioms Samples.bound
#print axioms Samples.launch
#print axioms Samples.gap

/-- Feed the preparation and threshold data into the deterministic
retirement argument. For an older launch, `x` can be after retirement,
so request the comparison only at a nearest retirement vertex. -/
theorem Route.tests_of_samples (A : Route V k n) {s : ℕ} {K : ℝ}
    (hk : 0 < k) (hN : 0 < N) (hL : 0 < L) (hπ : 0 < π) (hθ : 0 < θ)
    (parameter : K = 1 + 2 / (weight N L / (16 * k)))
    (unit : 1 ≤ 6 / (weight N L * π * θ))
    (upper : ∀ u v, E.cost u v ≤ dist u v)
    (launch : ∀ i, s ≤ i → ∀ t, i ≤ t → t ≤ A.retire K i → t ≤ n →
      ∀ z ∈ A.P t, 0 < A.d z i → Samples E k N (A.P i) y z z (A.d z i / (8 * k * L)) 1)
    (gap : ∀ i t, s ≤ t → t ≤ n → i ∈ A.live K t → 0 < A.d x t →
      (A.d x i ≤ 200 * K * A.d x t ∨
        ∃ p ∈ A.P t, A.d x t = dist x p ∧
          ∀ q ∈ A.P t, dist p q < A.d x t / 4 ∨ 10 * A.d x i < dist p q) →
      ∀ z ∈ A.P (A.retire K i), A.d x (A.retire K i) = dist x z →
        Samples E k N (A.P t) y x z (θ * A.d x t / L) π) :
    A.Tests x y s E.cost 1 (weight N L / (16 * k)) K (6 / (weight N L * π * θ)) := by
  refine ⟨by simpa using upper, E.triangle, E.nonneg _ _, le_rfl,
    by unfold weight; positivity, by simpa [one_add_one_eq_two] using parameter, unit, ?_, ?_⟩
  · intro i si t it tr tn z hz
    rcases (show 0 ≤ A.d z i from infDist_nonneg).eq_or_lt with eq | pos
    · rw [← eq,mul_zero]
      exact E.nonneg _ _
    exact (launch i si t it tr tn z hz pos).launch (A.small i (it.trans tn)) hk hN hL pos
  · intro i t st tn live pos test
    have endTime := A.retire_le K (((A.mem_live tn).mp live).1.trans tn)
    obtain ⟨z,hz,eq⟩ := (A.P (A.retire K i)).finite_toSet.isCompact.exists_infDist_eq_dist
      (A.nonempty _ endTime).to_set x
    have data := gap i t st tn live pos test z hz eq
    rw [show A.d x (A.retire K i) = dist x z from eq]
    exact data.gap (A.small t tn) hk hN hL pos hπ hθ upper

#print axioms Route.tests_of_samples
end GNRS.Assembly.Schedule
