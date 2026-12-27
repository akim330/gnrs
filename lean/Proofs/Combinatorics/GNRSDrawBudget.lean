import Proofs.Combinatorics.GNRSDrawAffine
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

/-!
# The scale and band budget at one shift

See `eq:edge` and `eq:planarf` in §6 of `Papers/gnrs-article.tex`.

For (21) in `Research/GNRSChangingLengths.md`, each endpoint can see
at most ten bands at a level. Each band charges at most three times the
shortened distance, and only if it sees an endpoint. A coefficient
`1 / (60 K)` therefore suffices when (19) has constant `K`.
-/

noncomputable section
open scoped Classical
namespace GNRS.Draw
open SimpleGraph Finset

variable {V ι : Type*} (L N : Finset ℕ) (dm : ℕ → V → V → ℝ)
  (U : V → ℕ → Prop) (R : ℕ → ℕ → Set V)

/-- Allow the full one-sided error when the band contains either end. -/
def bandCharge (a : ℕ × ℕ) (v z : V) :=
  if v ∈ R a.1 a.2 ∨ z ∈ R a.1 a.2 then 3 * dm a.1 v z else 0

/-- Sum over the at most twenty bands seen by the two endpoints.
If the level was inactive at both points, every charge vanishes. -/
lemma level_charge {j : ℕ} (nn : ∀ v z, 0 ≤ dm j v z)
    (sub : ∀ n ∈ N, ∀ v ∈ R j n, U v j)
    (bands : ∀ v, (N.filter fun n => v ∈ R j n).card ≤ 10)
    (v z : V) :
    (∑ n ∈ N, bandCharge dm R (j,n) v z) ≤
      if U v j ∨ U z j then 60 * dm j v z else 0 := by
  split
  · have hc : (N.filter fun n => v ∈ R j n ∨ z ∈ R j n).card ≤ 20 := by
      rw [filter_or]
      exact (card_union_le _ _).trans (Nat.add_le_add (bands v) (bands z))
    have hr : ((N.filter fun n => v ∈ R j n ∨ z ∈ R j n).card : ℝ) ≤ 20 := by
      exact_mod_cast hc
    dsimp only [bandCharge]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_right hr (nn v z)]
  · rename_i h
    have zero : ∀ n ∈ N, bandCharge dm R (j,n) v z = 0 := by
      intro n hn
      apply ite_eq_right
      exact fun he => h (he.imp (sub n hn v) (sub n hn z))
    exact (sum_eq_zero zero).le

/-- Insert the exact normalization into the level bound. -/
lemma charge_budget (K : ℝ) (hK : 0 < K)
    (nn : ∀ j ∈ L, ∀ v z, 0 ≤ dm j v z)
    (sub : ∀ j ∈ L, ∀ n ∈ N, ∀ v ∈ R j n, U v j)
    (bands : ∀ j ∈ L, ∀ v, (N.filter fun n => v ∈ R j n).card ≤ 10)
    {v z : V} {d : ℝ} (budget : (∑ j ∈ L with U v j ∨ U z j, dm j v z) ≤ K * d) :
    (60 * K)⁻¹ * ∑ a ∈ L ×ˢ N, bandCharge dm R a v z ≤ d := by
  apply (inv_mul_le_iff₀ (by positivity : 0 < 60 * K)).mpr
  rw [sum_product]
  apply (sum_le_sum fun j hj => level_charge N dm U R (nn j hj) (sub j hj) (bands j hj) v z).trans
  rw [← sum_filter, ← mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left budget (by norm_num)

/-- Construct (21) after fixing the shift. The gain conclusion holds
simultaneously for every successful pair and every eligible index of
that pair. -/
theorem fixed_shift (G : SimpleGraph V) (h : V → ℝ)
    (I : Finset ι) (x y : ι → V) (d : ι → ℝ)
    (p : ι → ℕ → ℕ → ℝ) (A : ι → Finset (ℕ × ℕ))
    (K c : ℝ) (hK : 0 < K)
    (nn : ∀ j ∈ L, ∀ v z, 0 ≤ dm j v z)
    (sub : ∀ j ∈ L, ∀ n ∈ N, ∀ v ∈ R j n, U v j)
    (bands : ∀ j ∈ L, ∀ v, (N.filter fun n => v ∈ R j n).card ≤ 10)
    (budget : ∀ v z, G.Adj v z → h v < h z →
      (∑ j ∈ L with U v j ∨ U z j, dm j v z) ≤ K * (h z - h v))
    (within : ∀ i ∈ I, A i ⊆ L ×ˢ N)
    (draw : ∀ j ∈ L, ∀ n ∈ N, ∃ P : Draw V, (∀ v, P.mean v = 0) ∧
      (∀ v z, G.Adj v z → h v < h z → ∀ r, P.f r v - P.f r z ≤ 3 * dm j v z) ∧
      (∀ v ∉ R j n, ∀ r, P.f r v = 0) ∧
      ∀ i ∈ I, (j,n) ∈ A i → P.Gain (x i) (y i) (c * d i * p i j n)) :
    ∃ Q : Draw V, (∀ v, Q.mean v = h v) ∧
      (∀ v z, G.Adj v z → h v < h z → ∀ r, Q.f r v ≤ Q.f r z) ∧
      ∀ i ∈ I, ∀ a ∈ A i, Q.Gain (x i) (y i) ((60 * K)⁻¹ * (c * d i * p i a.1 a.2)) := by
  let : Nonempty (Draw V) := ⟨fixed 0⟩
  choose! P hm hs hz hg using draw
  have step : ∀ a ∈ L ×ˢ N, ∀ v z, G.Adj v z → h v < h z → ∀ r,
      (P a.1 a.2).f r v - (P a.1 a.2).f r z ≤ bandCharge dm R a v z := by
    intro a ha v z e up r
    obtain ⟨hj, hn⟩ := mem_product.mp ha
    unfold bandCharge
    split
    · exact hs _ hj _ hn v z e up r
    · rename_i h0
      rw [hz _ hj _ hn v (not_or.mp h0).1, hz _ hj _ hn z (not_or.mp h0).2, sub_self]
  obtain ⟨Q, hmean, hup, hgain⟩ := ascend G h (L ×ˢ N) (fun a => P a.1 a.2)
    (bandCharge dm R) (show 0 < (60 * K)⁻¹ by positivity)
    (fun _ ha => hm _ (mem_product.mp ha).1 _ (mem_product.mp ha).2) step
    (fun v z e up => charge_budget L N dm U R K hK nn sub bands (budget v z e up))
  refine ⟨Q, hmean, hup, ?_⟩
  intro i hi a ha
  have h := within i hi ha
  obtain ⟨hj, hn⟩ := mem_product.mp h
  exact hgain a h _ _ _ (hg _ hj _ hn i hi ha)

#print axioms level_charge
#print axioms charge_budget
#print axioms fixed_shift

end GNRS.Draw
