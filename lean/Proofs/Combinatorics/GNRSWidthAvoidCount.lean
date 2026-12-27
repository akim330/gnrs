import Proofs.Combinatorics.GNRSWidthStation

/-!
# The marker count in a level interval

For `sub:markers` and `sub:avoid` in `Papers/gnrs-article.tex`, count markers
assigned to one anchor using a lower scale bound and the width of the level
interval. The logarithmic bound is stated with an integer `n` such that the
allowed scale ratio is at most `2^n`. Empty sets and repeated scales are permitted.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width.Station
open Finset
variable {X : Type*} {D : X → X → ℝ} {H R : X → ℝ} {A B C : Set X}
  {π : X → X} {k m n : ℕ} {M b L ρ W : ℝ} {x : X} {h0 : X → ℝ}
  (S : Station D H R A B π k m M b)
include S

lemma scale_zpow {y : X} (hy : y ∈ B) (hr : 0 < R y) :
    ∃ j : ℤ, R y = (2 : ℝ) ^ j :=
  S.dyadic _ hy (fun h => hr.ne' (S.zero _ h))

/-- The displayed level is the original height plus one small field. -/
lemma level_offset (hM : 0 < M) (hL : 0 ≤ L) (tiny : L ≤ 1)
    (baseline : ∀ p ∈ B, ∀ q ∈ B, |(h0 p - H p) - (h0 q - H q)| ≤ L * D p q)
    {y : X} (hy : y ∈ B) :
    50 * M * R y ≤ |h0 y - h0 (π y)| ∧ |h0 y - h0 (π y)| ≤ 300 * M * R y := by
  have eq (p : X) : H p + (h0 p - H p) = h0 p := by ring
  simpa only [eq] using S.perturbed (F := fun p => h0 p - H p) hM.le hL tiny baseline hy

variable [Finite X]

/-- A dyadic scale interval of ratio at most `2^n` contains at most
`n+1` scales, counting each with its permitted multiplicity. -/
theorem scale_count (hx : x ∈ A)
    (sub : ∀ y ∈ C, y ∈ B ∧ π y = x ∧ 0 < R y)
    (ratio : ∀ y ∈ C, ∀ z ∈ C, R y ≤ 2 ^ n * R z) :
    C.ncard ≤ m * (n + 1) := by
  rcases C.eq_empty_or_nonempty with rfl | hc
  · simp
  let := Fintype.ofFinite X
  obtain ⟨z, hz, least⟩ := Set.exists_min_image C R (Set.toFinite _) hc
  obtain ⟨j, hj⟩ := S.scale_zpow (sub z hz).1 (sub z hz).2.2
  let J := Icc j (j + n)
  let atScale (i : ℤ) := {y | y ∈ B ∧ π y = x ∧ R y = (2 : ℝ) ^ i}
  have cover : C.toFinset ⊆ J.biUnion (fun i => (atScale i).toFinset) := by
    intro y hy
    have h := Set.mem_toFinset.mp hy
    obtain ⟨hb, he, hr⟩ := sub y h
    obtain ⟨i, hi⟩ := S.scale_zpow hb hr
    refine mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨?_, ?_⟩, Set.mem_toFinset.mpr ⟨hb, he, hi⟩⟩
    · apply (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
      rw [← hj, ← hi]
      exact least y h
    · apply (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, ← hi, ← hj, mul_comm]
      exact ratio y h z hz
  rw [Set.ncard_eq_toFinset_card']
  apply (card_le_card cover).trans
  have count (i : ℤ) (_ : i ∈ J) : (atScale i).toFinset.card ≤ m := by
    rw [← Set.ncard_eq_toFinset_card']
    exact S.count x hx _ (by positivity)
  apply (card_biUnion_le_card_mul _ _ _ count).trans
  rw [show J.card = n + 1 from by unfold J; rw [Int.card_Icc]; omega, mul_comm]

/-- The ratio bound follows from the lower scale and an interval of
width `W` containing the *displayed* levels of the markers. -/
theorem interval_count (hM : 0 < M) (hL : 0 ≤ L) (tiny : L ≤ 1)
    (baseline : ∀ p ∈ B, ∀ q ∈ B, |(h0 p - H p) - (h0 q - H q)| ≤ L * D p q)
    (hx : x ∈ A) (hρ : 0 < ρ)
    (sub : ∀ y ∈ C, y ∈ B ∧ π y = x ∧ ρ ≤ R y)
    (width : ∀ y ∈ C, ∀ z ∈ C, |h0 y - h0 z| ≤ W)
    (ratio : 6 + W / (50*M*ρ) ≤ 2^n) :
    C.ncard ≤ m * (n + 1) := by
  apply S.scale_count hx
  · intro y hy
    obtain ⟨hb, he, hr⟩ := sub y hy
    exact ⟨hb, he, hρ.trans_le hr⟩
  intro y hy z hz
  obtain ⟨yb, ye, -⟩ := sub y hy
  obtain ⟨zb, ze, zr⟩ := sub z hz
  have yl := (S.level_offset hM hL tiny baseline yb).1
  have zu := (S.level_offset hM hL tiny baseline zb).2
  rw [ye] at yl
  rw [ze] at zu
  have hW := (abs_nonneg _).trans (width y hy z hz)
  have nonneg : 0 ≤ 2^n - (6:ℝ) := by
    linarith only [ratio, show 0 ≤ W / (50*M*ρ) by positivity]
  have scaled := (div_le_iff₀ (by positivity : 0 < 50*M*ρ)).mp
    (show W / (50*M*ρ) ≤ 2^n - 6 by linarith only [ratio])
  have lift := mul_le_mul_of_nonneg_left zr
    (show 0 ≤ (2^n - 6)*(50*M) from mul_nonneg nonneg (by positivity))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 50*M)
  linarith only [yl, zu, width y hy z hz, abs_sub_le (h0 y) (h0 z) (h0 x), scaled, lift]

#print axioms scale_zpow
#print axioms level_offset
#print axioms scale_count
#print axioms interval_count

end GNRS.Width.Station
