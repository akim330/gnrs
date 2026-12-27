module

public import Proofs.Combinatorics.GNRSDraw
public import Mathlib.Data.Fintype.Sigma

/-!
# Finite mixtures of scalar function laws

The outer sample can live in an arbitrary universe. Reindex the
dependent sum of outcome types only after drawing the inner function.
This keeps the same sample for all vertices and preserves every
pointwise requirement, including on rows of zero weight.
-/

@[expose] public section

noncomputable section
namespace GNRS.Draw
open Finset

/-- Mixture with a conditional function law defined on the support. -/
theorem mixture_on {V α : Type*} (s : Finset α) (w : α → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ht : ∑ i ∈ s, w i = 1) (P : s → Draw V) :
    ∃ Q : Draw V,
      (∀ v, Q.mean v = ∑ i : s, w i * (P i).mean v) ∧
      (∀ v z t, Q.spread v z t = ∑ i : s, w i * (P i).spread v z t) ∧
      ∀ r, ∃ i : s, ∃ k, Q.f r = (P i).f k := by
  let W : (Σ i : s, (P i).Ω) → ℝ := fun k => w k.1 * (P k.1).w k.2
  let F : (Σ i : s, (P i).Ω) → V → ℝ := fun k => (P k.1).f k.2
  have hp : ∀ k, 0 ≤ W k := fun k => mul_nonneg (hw _ k.1.property) ((P k.1).pos _)
  have hh : ∑ k, W k = 1 := by
    rw [Fintype.sum_sigma]
    simp only [W, ← mul_sum, Draw.total, mul_one]
    exact (sum_coe_sort s w).trans ht
  obtain ⟨Q, hm, hd, hs⟩ := reindex W hp hh F
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro v
    rw [hm, Fintype.sum_sigma]
    simp only [W, F, mean, mul_sum, mul_assoc]
  · intro v z t
    rw [hd, Fintype.sum_sigma]
    simp only [W, F, spread, mul_sum, mul_assoc]
  · intro r
    obtain ⟨k, hk⟩ := hs r
    exact ⟨k.1, k.2, hk⟩

/-- Mixture with a law given on the whole index type. -/
theorem mixture {V α : Type*} (s : Finset α) (w : α → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ht : ∑ i ∈ s, w i = 1) (P : α → Draw V) :
    ∃ Q : Draw V,
      (∀ v, Q.mean v = ∑ i ∈ s, w i * (P i).mean v) ∧
      (∀ v z t, Q.spread v z t = ∑ i ∈ s, w i * (P i).spread v z t) ∧
      ∀ r, ∃ i ∈ s, ∃ k, Q.f r = (P i).f k := by
  obtain ⟨Q, hm, hd, hs⟩ := mixture_on s w hw ht (fun i => P i)
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro v
    exact (hm v).trans (sum_coe_sort s (fun i => w i * (P i).mean v))
  · intro v z t
    exact (hd v z t).trans (sum_coe_sort s (fun i => w i * (P i).spread v z t))
  · intro r
    obtain ⟨i, hi⟩ := hs r
    exact ⟨i, i.property, hi⟩

end GNRS.Draw
