import Proofs.Combinatorics.GNRSDrawSigns
import Proofs.Combinatorics.GNRSChopLaw

/-!
# Signed active pieces of a padded partition

See §6.4 (`sub:selected`) in `Papers/gnrs-article.tex`.

For the selected demands in §11 of `Research/GNRSChangingLengths.md`,
use the finite chopping law in the shortened metric. Activate only cells
containing a center. The sampled sign function vanishes outside the
diameter neighborhood of the centers. Every pair from a center to a
vertex farther than that diameter has an absolute difference lower bound
uniform over additive offsets.
-/

noncomputable section
namespace GNRS.Draw
open SimpleGraph Problem Cells Chop Finset

variable {V : Type*}

/-- Parts with no selected center are replaced by the empty set. -/
def activeFamily (C : Set V) (L : V → V) {D : ℝ} (hd : 0 < D) : Family V V where
  cell j := {v | L v = j ∧ ∃ x ∈ C, L x = j}
  size _ := D
  unq _ _ _ hx hy := hx.1.symm.trans hy.1
  pos _ := hd

/-- Apply the sign process at one realized partition. -/
theorem active_signs [MetricSpace V] [Fintype V] (C : Set V) (L : V → V)
    {D r : ℝ} (hd : 0 < D) (hr : r ≤ D) (diam : ∀ x y, L x = L y → dist x y ≤ D) :
    ∃ P : Draw V, (∀ v, P.mean v = 0) ∧
      (∀ v z i, |P.f i v - P.f i z| ≤ 2 * dist v z) ∧
      (∀ v, (∀ x ∈ C, D < dist v x) → ∀ i, P.f i v = 0) ∧
      ∀ x ∈ C, ∀ y, D < dist x y → (∀ z, dist x z ≤ r → L z = L x) → P.Gain x y r := by
  let F := activeFamily C L hd
  obtain ⟨P, hm, hl, ho, hg⟩ := signs F
  refine ⟨P, hm, hl, ?_, ?_⟩
  · intro v hv
    apply ho
    rintro j ⟨h, x, hx, e⟩
    exact (hv x hx).not_ge (diam v x (h.trans e.symm))
  · intro x hx y hxy pad
    have hx' : x ∈ F.cell (L x) := ⟨rfl, x, hx, rfl⟩
    have hy : y ∉ F.cell (L x) := fun h => hxy.not_ge (diam x y h.1.symm)
    apply (hg _ _ hx' _ hy).mono
    exact F.padded hx' hr fun z hz => ⟨pad z hz.le, x, hx, rfl⟩

/-- A positive contribution from one chosen word suffices, regardless
of the behavior under every other partition word. -/
theorem padded_signs [MetricSpace V] [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (realized : Realized G) (ex : ¬ Minor (⊤ : SimpleGraph (Fin k)) G)
    (C : Set V) {D : ℝ} (hd : 0 < D) :
    ∃ P : Draw V, (∀ v, P.mean v = 0) ∧
      (∀ v z i, |P.f i v - P.f i z| ≤ 2 * dist v z) ∧
      (∀ v, (∀ x ∈ C, D < dist v x) → ∀ i, P.f i v = 0) ∧
      ∀ x ∈ C, ∀ y, D < dist x y → P.Gain x y (prob k * (alpha k * D)) := by
  have hf : 0 < Chop.factor k := by linarith only [factor_ge k]
  let r := D / Chop.factor k
  have hr : 0 < r := div_pos hd hf
  have hscale : Chop.factor k * r = D := mul_div_cancel₀ _ hf.ne'
  have hpad : alpha k * D = r / 8 := by unfold alpha r; rw [div_eq_mul_inv D]; ring
  have hra : alpha k * D ≤ D :=
    mul_le_of_le_one_left hd.le ((alpha_le k).trans (by norm_num))
  obtain ⟨label, diam, pad⟩ := partition_family realized ex hr
  rw [hscale] at diam
  rw [← hpad] at pad
  choose Q hm hl ho hg using fun b => active_signs C (label b) hd hra (diam b)
  obtain ⟨P, hmean, hspread, hs⟩ := mixture univ (fun _ => prob k)
    (fun _ _ => (prob_pos k).le) (prob_total k) Q
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro v
    rw [hmean]
    exact sum_eq_zero fun i _ => by rw [hm i, mul_zero]
  · intro v z i
    obtain ⟨b, _, j, e⟩ := hs i
    rw [e]
    exact hl b v z j
  · intro v hv i
    obtain ⟨b, _, j, e⟩ := hs i
    rw [e]
    exact ho b v hv j
  · intro x hx y hxy t
    obtain ⟨b, hb⟩ := pad x
    rw [hspread]
    apply (mul_le_mul_of_nonneg_left (hg b x hx y hxy hb t) (prob_pos k).le).trans
    exact single_le_sum (f := fun i => prob k * (Q i).spread x y t)
      (fun i _ => mul_nonneg (prob_pos k).le ((Q i).spread_nonneg x y t)) (mem_univ b)

/-- The metric-space instance is local to this theorem, so a different
density can be used at the next level on the very same vertex type. -/
theorem metric_signs [Fintype V] {G : SimpleGraph V} {k : ℕ} {m : V → V → ℝ}
    (gc : G.Connected) (hm : Lengths G m) (ex : ¬ Minor (⊤ : SimpleGraph (Fin k)) G)
    (C : Set V) {D : ℝ} (hd : 0 < D) :
    ∃ P : Draw V, (∀ v, P.mean v = 0) ∧
      (∀ v z i, |P.f i v - P.f i z| ≤ 2 * distance G m v z) ∧
      (∀ v, (∀ x ∈ C, D < distance G m v x) → ∀ i, P.f i v = 0) ∧
      ∀ x ∈ C, ∀ y, D < distance G m x y → P.Gain x y (prob k * (alpha k * D)) := by
  let : MetricSpace V := hm.metric gc
  exact padded_signs (realized_of_distance gc (hm.reduce_eq gc)) ex C hd

#print axioms activeFamily
#print axioms active_signs
#print axioms padded_signs
#print axioms metric_signs

end GNRS.Draw
