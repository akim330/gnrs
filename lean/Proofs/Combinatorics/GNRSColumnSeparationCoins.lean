import Proofs.Combinatorics.GNRSColumnSeparation
import Proofs.Combinatorics.GNRSColumnSeparationPacking
import Mathlib.Data.Fintype.BigOperators

/-!
# Isolating a group with one shared family of fair coins

The pinned `secondary.tex` and `assembly.tex` prescribe the mode,
orientation and coins for groups near one of two endpoints. Other group
coins are free. The chosen prescriptions can depend on the requested
pair. The probability distribution is the same for all pairs and
depends on the past only through the finite family of available coins.
-/

noncomputable section
namespace GNRS.Column.Separation
open scoped Classical
open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Uniform mass on assignments of one bit to each index. -/
def coinWeight (_ : I → Bool) : ℝ := ((2 : ℝ) ^ Fintype.card I)⁻¹

/-- The full execution weight of a partial assignment depends only on
how many bits it prescribes. No loss occurs for the remaining indices. -/
lemma prescribe (S : Finset I) (v : I → Bool) :
    mass coinWeight (fun ω => ∀ i ∈ S, ω i = v i) = ((2 : ℝ) ^ S.card)⁻¹ := by
  let options (i : I) : Finset Bool := if i ∈ S then {v i} else univ
  have filter : (univ.filter fun ω : I → Bool => ∀ i ∈ S, ω i = v i) =
      Fintype.piFinset options := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine ⟨fun h i => ?_, fun h i hi => ?_⟩
    · by_cases hi : i ∈ S
      · simp [options,hi,h i hi]
      · simp [options,hi]
    · simpa [options,hi] using h i
  have card : (Fintype.piFinset options).card = 2 ^ Sᶜ.card := by
    rw [Fintype.card_piFinset]
    have size (i : I) : (options i).card = if i ∈ Sᶜ then 2 else 1 := by
      by_cases hi : i ∈ S <;> simp [options,hi]
    simp only [size]
    rw [Fintype.prod_extend_by_one, Finset.prod_const]
  rw [mass]
  trans ∑ ω ∈ univ.filter (fun ω : I → Bool => ∀ i ∈ S, ω i = v i), coinWeight ω
  · rw [sum_filter]
    refine sum_congr rfl fun _ _ => ?_
    split <;> simp
  rw [filter]
  unfold coinWeight
  rw [sum_const, nsmul_eq_mul, card, Nat.cast_pow, Nat.cast_ofNat,
    ← S.card_add_card_compl, pow_add, mul_inv, mul_left_comm,
    mul_inv_cancel₀ (by positivity), mul_one]

/-- The weights sum to one, including for an empty index type. -/
lemma coin_total (I : Type*) [Fintype I] [DecidableEq I] :
    ∑ ω : I → Bool, coinWeight ω = 1 := by
  simpa [mass] using prescribe (∅ : Finset I) (fun _ => false)

/-- A lower bound event for a prescribed finite set of coins. A bound
on its cardinality may be used instead of the exact number. -/
lemma coin_gain (success : (I → Bool) → Prop) (S : Finset I) (v : I → Bool) {n : ℕ}
    (hS : S.card ≤ n) (hit : ∀ ω, (∀ i ∈ S, ω i = v i) → success ω) :
    ((2 : ℝ) ^ n)⁻¹ ≤ mass coinWeight success := by
  refine (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hS)).trans ?_
  rw [← prescribe S v]
  unfold mass
  refine sum_le_sum fun ω _ => ?_
  by_cases good : ∀ i ∈ S, ω i = v i
  · rw [ite_eq_left good, ite_eq_left (hit _ good)]
  · rw [ite_eq_right good]
    split
    · unfold coinWeight
      positivity
    · exact le_rfl

omit [Fintype I] in
/-- The groups that can act at x or y require at most twice the packing
bound. Add three bits for the mode and orientation and one spare bit.
This bound does not involve the total number of groups. -/
theorem prescribed_count {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (x y extra : Finset I) (bx : Packing.Ball X x) (by' : Packing.Ball Y y)
    (other : extra.card ≤ 4) :
    (x ∪ y ∪ extra).card ≤ 2 * 1600000002 + 4 := by
  have left := bx.bound
  have right := by'.bound
  rw [Fintype.card_coe] at left right
  have h := card_union_le x y
  have h' := card_union_le (x ∪ y) extra
  omega

variable {Ω : Type*} [Fintype Ω]

/-- Two height exclusions and two radial exclusions suffice even when
the tests are correlated. The tests are on the old data and are made
before the mode and group coins are sampled. -/
lemma interior_mass {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (eligible good h₁ h₂ r₁ r₂ : Ω → Prop)
    (cover : ∀ ω, eligible ω → good ω ∨ h₁ ω ∨ h₂ ω ∨ r₁ ω ∨ r₂ ω)
    (height₁ : mass w h₁ ≤ 21 / 100 * mass w eligible)
    (height₂ : mass w h₂ ≤ 21 / 100 * mass w eligible)
    (radial₁ : mass w r₁ ≤ 81 / 1000 * mass w eligible)
    (radial₂ : mass w r₂ ≤ 81 / 1000 * mass w eligible) :
    mass w eligible / 4 ≤ mass w good := by
  have pos : 0 ≤ mass w eligible := sum_nonneg fun ω _ => by split <;> simp [hw]
  have all : mass w eligible ≤ mass w good + mass w h₁ + mass w h₂ + mass w r₁ + mass w r₂ := by
    simp only [mass, ← sum_add_distrib]
    refine sum_le_sum fun ω _ => ?_
    have nn (p : Prop) : 0 ≤ (if p then w ω else 0) := by split <;> simp [hw]
    have a := nn (good ω)
    have b := nn (h₁ ω)
    have c := nn (h₂ ω)
    have d := nn (r₁ ω)
    have e := nn (r₂ ω)
    by_cases he : eligible ω
    · rw [ite_eq_left he]
      rcases cover ω he with h|h|h|h|h <;> rw [ite_eq_left h] <;> linarith
    · rw [ite_eq_right he]
      linarith
  linarith only [height₁,height₂,radial₁,radial₂,all,pos]

/-- Average over arbitrary past-dependent lists of cells and groups.
The bound n = 2 * 1600000002 + 4 is supplied by `prescribed_count`.
A prescription is chosen separately for each good past. Fresh clipping
noises can be integrated afterwards since the gain holds for every value
of those noises. -/
theorem local_success {J : Ω → Type*} [∀ ω, Fintype (J ω)] [∀ ω, DecidableEq (J ω)]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    {eligible good : Ω → Prop} (interior : mass w eligible / 4 ≤ mass w good)
    (success : ∀ ω, (J ω → Bool) → Prop) {n : ℕ}
    (hit : ∀ ω, good ω → ∃ (S : Finset (J ω)) (v : J ω → Bool), S.card ≤ n ∧
      ∀ c, (∀ i ∈ S, c i = v i) → success ω c) :
    ((2 : ℝ) ^ (n + 2))⁻¹ * mass w eligible ≤
      ∑ ω, w ω * mass coinWeight (success ω) := by
  calc
    _ = mass w eligible / 4 * ((2 : ℝ) ^ n)⁻¹ := by
      rw [pow_add, mul_inv]
      ring
    _ ≤ mass w good * ((2 : ℝ) ^ n)⁻¹ :=
      mul_le_mul_of_nonneg_right interior (by positivity)
    _ ≤ _ := by
      rw [mass, sum_mul]
      refine sum_le_sum fun ω _ => ?_
      split
      · rename_i hg
        obtain ⟨S,v,hS,works⟩ := hit ω hg
        exact mul_le_mul_of_nonneg_left (coin_gain _ S v hS works) (hw _)
      · rw [zero_mul]
        apply mul_nonneg (hw ω)
        unfold mass coinWeight
        exact sum_nonneg fun _ _ => by split <;> positivity

#print axioms prescribe
#print axioms coin_total
#print axioms coin_gain
#print axioms prescribed_count
#print axioms interior_mass
#print axioms local_success

end GNRS.Column.Separation
