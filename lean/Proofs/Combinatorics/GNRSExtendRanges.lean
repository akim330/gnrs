import Proofs.Combinatorics.GNRSExtendNear
import Proofs.Combinatorics.GNRSExtendCells
import Proofs.Combinatorics.GNRSExtendMiddle

/-!
# Averaging the two families of padded cells

The first two ranges of `lem:loc` in `Papers/gnrs-article.tex` use
distance `ρ` from the terminals and its smaller multiple `τ * ρ`.
Each central vertex has a favorable parity and partition word. For a
short pair that cell contains both endpoints. For the intermediate
range the cell in the second family omits the other endpoint.
-/

noncomputable section
namespace GNRS.Extend
open Assembly Cells Finset

variable {V : Type*} [MetricSpace V] {Ω : Type} [Fintype Ω]
  {ρ h : V → ℝ} {α p β τ η : ℝ}

/-- The component property is needed only on these small distant
subsets. Each partition uses the hypothesis before averaging. -/
def SmallLaw (ρ h : V → ℝ) (β : ℝ) : Prop :=
  ∀ (T : Set V) (R : ℝ), 0 < R → (∀ x ∈ T, ∀ y ∈ T, dist x y ≤ R) →
    (∀ x ∈ T, 16 * R < ρ x) → Inside dist h β T

/-- The threshold for the short-pair range. -/
def cutoff (α : ℝ) : ℝ := α / 576

/-- The intermediate contribution before averaging the partition
indices. -/
def outFactor (α τ η : ℝ) : ℝ := α * τ * η / 96

lemma outFactor_pos (ha : 0 < α) (ht : 0 < τ) (he : 0 < η) :
    0 < outFactor α τ η := by
  unfold outFactor
  positivity

lemma scale_lip (lip : ∀ x y, |ρ x - ρ y| ≤ dist x y)
    (ht : 0 < τ) (hu : τ ≤ 1) (x y : V) :
    |τ * ρ x - τ * ρ y| ≤ dist x y := by
  rw [← mul_sub, abs_mul, abs_of_pos ht]
  exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (lip x y)

variable [Fintype V]
  (hh : ∀ x y, |h x - h y| ≤ dist x y)
  (lip : ∀ x y, |ρ x - ρ y| ≤ dist x y)
  (ha : 0 < α) (hu : α ≤ 1)
  (part : Partitions V Ω α)
  (hp : 0 < p) (ht : (∑ _ : Bool × Ω, p) = 1)

include hh lip ha hu part hp ht

/-- At distance at most `cutoff α * ρ x` the same cell pays both
endpoints through their two interior weights. -/
theorem short_range (localLaw : SmallLaw ρ h β) :
    ∃ M : Law V, (∀ x y, M.oneMass x - M.oneMass y = h x - h y) ∧
      (∀ x y, M.cost x y ≤ dist x y) ∧
      ∀ x y, dist x y ≤ cutoff α * ρ x → p * nearFactor α β * dist x y ≤ M.cost x y := by
  obtain ⟨J, P, hs, hg⟩ := cells ρ lip ha hu part
  choose L hm hd hl using fun b => near_law (P b) hh ha (hs b).diam
    (fun i => localLaw _ _ ((P b).pos i) ((hs b).diam i) ((hs b).away i))
  obtain ⟨M, hm', hu', lo⟩ := mix (fun _ => p) (fun _ => hp.le) ht L hm hd
  refine ⟨M, hm', hu', ?_⟩
  intro x y hxy
  by_cases he : x = y
  · subst y
    simp
  have hn := dist_pos.mpr he
  have hx : 0 < ρ x := by
    by_contra! hc
    exact hn.not_ge (hxy.trans (mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg ha.le (by norm_num)) hc))
  obtain ⟨b, i, _, hr, _, pad⟩ := hg x hx
  have hm' : dist x y ≤ α * (P b).size i / 2 := by
    unfold cutoff at hxy
    linarith only [hxy, mul_le_mul_of_nonneg_left hr ha.le, hn]
  obtain ⟨h₁, h₂, h₃, h₄⟩ := (P b).pair_pad ha hu hm' pad
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hl b i x h₁ y h₂ h₃ h₄) hp.le).trans (lo b x y)

/-- The reduced radius ensures the second endpoint leaves the
cell. The lower bound on `ρ x` then controls its starting weight. -/
theorem intermediate_range (ht' : 0 < τ) (hu' : τ ≤ 1) (he : 0 < η) :
    ∃ M : Law V, (∀ x y, M.oneMass x - M.oneMass y = h x - h y) ∧
      (∀ x y, M.cost x y ≤ dist x y) ∧
      ∀ x y, η * dist x y ≤ ρ x → τ * ρ x ≤ dist x y →
        p * outFactor α τ η * dist x y ≤ M.cost x y := by
  obtain ⟨J, P, hs, hg⟩ := cells (fun x => τ * ρ x) (scale_lip lip ht' hu') ha hu part
  choose L hm hd hl using fun b => out_law hh (P b)
  obtain ⟨M, hm', hu'', lo⟩ := mix (fun _ => p) (fun _ => hp.le) ht L hm hd
  refine ⟨M, hm', hu'', ?_⟩
  intro x y h₁ h₂
  by_cases hxy : x = y
  · subst y
    simp
  have hx := mul_pos ht' ((mul_pos he (dist_pos.mpr hxy)).trans_le h₁)
  obtain ⟨b, i, hi, hr, hw, _⟩ := hg x hx
  have hy : y ∉ (P b).cell i := by
    intro hy
    have hu := (hs b).away i x hi
    change 16 * (P b).size i < τ * ρ x at hu
    linarith only [hu, (hs b).diam i x hi y hy, h₂, (P b).pos i]
  have gain := (mul_le_mul_of_nonneg_left h₁ ht'.le).trans hr
  have h₃ : outFactor α τ η * dist x y ≤ (P b).weight x / 2 := by
    unfold outFactor
    linarith only [mul_le_mul_of_nonneg_left gain ha.le, hw]
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (h₃.trans (hl b i x hi y hy)) hp.le).trans (lo b x y)

#print axioms SmallLaw
#print axioms outFactor_pos
#print axioms scale_lip
#print axioms short_range
#print axioms intermediate_range

end GNRS.Extend
