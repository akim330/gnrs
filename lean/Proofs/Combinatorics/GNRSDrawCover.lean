import Proofs.Combinatorics.GNRSDrawBudget
import Proofs.Combinatorics.GNRSDrawMixture

/-!
# Covering the demands omitted by selection

See `eq:unselected` in §6 of `Papers/gnrs-article.tex`.

This proves (22) of `Research/GNRSChangingLengths.md` from the padding
and counting estimates of §10 and the per-index laws. At a fixed shift
every eligible index gives a lower bound on the *same* expected absolute
difference. Sum the bounds and divide by the deterministic upper bound
on their number. Averaging this inequality over the finite shift law
avoids making any random choice depend on the demand.
-/

noncomputable section
open scoped Classical
namespace GNRS.Draw
open SimpleGraph Finset

/-- The only losses here are the edge normalization, the mass fraction
and the uniform bound on the number of eligible indices. -/
def factor (K B c : ℝ) := (60 * K)⁻¹ * c * (3 / 4) / B

lemma factor_pos {K B c : ℝ} (hK : 0 < K) (hB : 0 < B) (hc : 0 < c) :
    0 < factor K B c := by unfold factor; positivity

/-- A pointwise packing bound and the first moment of the successful
mass suffice. In particular the sets of eligible indices may be empty
at individual shifts. -/
lemma cover_average {α β : Type*} (S : Finset α) (w : α → ℝ) (A : α → Finset β)
    (p : β → ℝ) (f : α → ℝ) {K B c d : ℝ}
    (hw : ∀ t ∈ S, 0 ≤ w t) (hf : ∀ t ∈ S, 0 ≤ f t)
    (hK : 0 < K) (hB : 0 < B) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (count : ∀ t ∈ S, ((A t).card : ℝ) ≤ B)
    (mass : 3 / 4 ≤ ∑ t ∈ S, w t * ∑ a ∈ A t, p a)
    (pay : ∀ t ∈ S, ∀ a ∈ A t, (60 * K)⁻¹ * (c * d * p a) ≤ f t) :
    factor K B c * d ≤ ∑ t ∈ S, w t * f t := by
  let q := (60 * K)⁻¹ * c * d
  have hq : 0 ≤ q := by unfold q; positivity
  have one : ∀ t ∈ S, q * ∑ a ∈ A t, p a ≤ f t * B := by
    intro t ht
    rw [mul_sum]
    calc
      _ ≤ ∑ _a ∈ A t, f t := sum_le_sum fun a ha => by
        unfold q
        linarith only [pay t ht a ha]
      _ ≤ f t * B := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (count t ht) (hf t ht)
  rw [show factor K B c * d = q * (3 / 4) / B by unfold factor q; ring]
  apply (div_le_iff₀ hB).mpr
  apply (mul_le_mul_of_nonneg_left mass hq).trans
  rw [mul_sum, sum_mul]
  apply sum_le_sum
  intro t ht
  rw [mul_left_comm, mul_assoc (w t) (f t) B]
  exact mul_le_mul_of_nonneg_left (one t ht) (hw t ht)

/-- A single function law for all omitted demands. The assumption on
`draw` is the conclusion of the cell argument after averaging over the
partitions at an index and retaining the original success probability. -/
theorem cover {V ι : Type*} (G : SimpleGraph V) (h : V → ℝ)
    (L N : Finset ℕ) (dm : ℕ → V → V → ℝ)
    (S : Finset ℝ) (w : ℝ → ℝ) (hw : ∀ t ∈ S, 0 ≤ w t) (ht : ∑ t ∈ S, w t = 1)
    (U : ℝ → V → ℕ → Prop) (R : ℝ → ℕ → ℕ → Set V)
    (I : Finset ι) (x y : ι → V) (d : ι → ℝ) (hd : ∀ i ∈ I, 0 ≤ d i)
    (p : ι → ℕ → ℕ → ℝ) (A : ι → ℝ → Finset (ℕ × ℕ))
    (K B c : ℝ) (hK : 0 < K) (hB : 0 < B) (hc : 0 ≤ c)
    (nn : ∀ j ∈ L, ∀ v z, 0 ≤ dm j v z)
    (sub : ∀ t ∈ S, ∀ j ∈ L, ∀ n ∈ N, ∀ v ∈ R t j n, U t v j)
    (bands : ∀ t ∈ S, ∀ j ∈ L, ∀ v, (N.filter fun n => v ∈ R t j n).card ≤ 10)
    (budget : ∀ t ∈ S, ∀ v z, G.Adj v z → h v < h z →
      (∑ j ∈ L with U t v j ∨ U t z j, dm j v z) ≤ K * (h z - h v))
    (within : ∀ i ∈ I, ∀ t ∈ S, A i t ⊆ L ×ˢ N)
    (count : ∀ i ∈ I, ∀ t ∈ S, ((A i t).card : ℝ) ≤ B)
    (mass : ∀ i ∈ I, 3 / 4 ≤ ∑ t ∈ S, w t * ∑ a ∈ A i t, p i a.1 a.2)
    (draw : ∀ t ∈ S, ∀ j ∈ L, ∀ n ∈ N, ∃ P : Draw V, (∀ v, P.mean v = 0) ∧
      (∀ v z, G.Adj v z → h v < h z → ∀ r, P.f r v - P.f r z ≤ 3 * dm j v z) ∧
      (∀ v ∉ R t j n, ∀ r, P.f r v = 0) ∧
      ∀ i ∈ I, (j,n) ∈ A i t → P.Gain (x i) (y i) (c * d i * p i j n)) :
    ∃ Q : Draw V, (∀ v, Q.mean v = h v) ∧
      (∀ v z, G.Adj v z → h v < h z → ∀ r, Q.f r v ≤ Q.f r z) ∧
      ∀ i ∈ I, Q.Gain (x i) (y i) (factor K B c * d i) := by
  let : Nonempty (Draw V) := ⟨fixed 0⟩
  choose! P hm hu hg using fun t ht => fixed_shift L N dm (fun v => U t v) (R t)
    G h I x y d p (fun i => A i t) K c hK nn (sub t ht) (bands t ht)
    (budget t ht) (fun i hi => within i hi t ht) (draw t ht)
  obtain ⟨Q, hmean, hspread, hs⟩ := mixture S w hw ht P
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro v
    rw [hmean]
    calc
      _ = ∑ t ∈ S, w t * h v := sum_congr rfl fun t ht => by rw [hm t ht]
      _ = h v := by rw [← sum_mul, ht, one_mul]
  · intro v z e up r
    obtain ⟨t, ht, k, hrow⟩ := hs r
    rw [hrow]
    exact hu t ht v z e up k
  · intro i hi b
    rw [hspread]
    exact cover_average S w (A i) (fun a => p i a.1 a.2)
      (fun t => (P t).spread (x i) (y i) b) hw
      (fun t _ => (P t).spread_nonneg _ _ _) hK hB hc (hd i hi) (count i hi)
      (mass i hi) (fun t ht a ha => hg t ht i hi a ha b)

#print axioms factor_pos
#print axioms cover_average
#print axioms cover

end GNRS.Draw
