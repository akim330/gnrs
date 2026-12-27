import Proofs.Combinatorics.GNRSColumnSeparationNoise
import Proofs.Combinatorics.GNRSColumnSeparationCoins
import Mathlib.Data.Int.Interval

/-!
# Finite random shifts for height bands and radial layers

At one scale of the pinned `scale-setup.tex`, the offset is drawn from
one period of an equally spaced grid. Near a fixed point every possible
layer boundary belongs to one integer interval. Projecting that interval
modulo the grid size counts each bad offset at most once, including where
the interval wraps around the end of a period. This gives the probability
bounds used both for interior tests and for chart persistence.
-/

noncomputable section
namespace GNRS.Column.Separation
open Finset
open scoped Classical

variable {n : ℕ} {δ t : ℝ}

/-- The offset j places a layer boundary within distance t of x.
The width of a layer is (n+1)δ. The grid includes the left endpoint
of one period and omits the right endpoint. -/
def Boundary (δ x t : ℝ) (j : Fin (n + 1)) : Prop :=
  ∃ k : ℤ, |x - δ * (((j.val : ℤ) + (n + 1 : ℤ) * k : ℤ) : ℝ)| ≤ t

/-- The number of possible offsets does not exceed the number of
integer grid points in the test interval. -/
lemma boundary_count (x : ℝ) (hδ : 0 < δ) (ht : 0 ≤ t) :
    δ * ((univ.filter (Boundary (n := n) δ x t)).card : ℝ) ≤ 2 * t + δ := by
  let a := ⌈(x - t) / δ⌉
  let b := ⌊(x + t) / δ⌋
  let boundary := univ.filter (Boundary (n := n) δ x t)
  let residue := fun z : ℤ => (z % (n + 1 : ℤ)).toNat
  have cover : boundary.image Fin.val ⊆ (Icc a b).image residue := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨k,hk⟩ := (mem_filter.mp hi).2
    refine mem_image.mpr ⟨(i.val : ℤ) + (n + 1 : ℤ) * k, ?_, ?_⟩
    · obtain ⟨l,r⟩ := abs_le.mp hk
      rw [mem_Icc]
      exact ⟨Int.ceil_le.mpr ((div_le_iff₀ hδ).mpr (by linarith)),
        Int.le_floor.mpr ((le_div_iff₀ hδ).mpr (by linarith))⟩
    · unfold residue
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      simp
  have h := (card_le_card cover).trans card_image_le
  rw [card_image_of_injective _ Fin.val_injective] at h
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hδ.le).trans ?_
  by_cases ab : a ≤ b + 1
  · have size : ((Icc a b).card : ℝ) = (b : ℝ) + 1 - a := by
      exact_mod_cast Int.card_Icc_of_le a b ab
    have left : x - t ≤ a * δ := (div_le_iff₀ hδ).mp (Int.le_ceil _)
    have right : (b : ℝ) * δ ≤ x + t := (le_div_iff₀ hδ).mp (Int.floor_le _)
    rw [size]
    linarith only [left,right]
  · rw [Int.card_Icc, Int.toNat_of_nonpos (by omega), Nat.cast_zero, mul_zero]
    positivity

/-- Probability for one height shift or radial origin. A region
boundary cutting a closed ball is covered by this event. -/
theorem boundary_mass (n : ℕ) (x : ℝ) (hδ : 0 < δ) (ht : 0 ≤ t) :
    mass uniform (Boundary (n := n) δ x t) ≤ (2 * t + δ) / (δ * (n + 1 : ℝ)) := by
  have h := boundary_count (n := n) x hδ ht
  unfold mass uniform
  rw [← sum_filter, sum_const, nsmul_eq_mul, Fintype.card_fin, Nat.cast_add, Nat.cast_one,
    le_div_iff₀ (by positivity)]
  rwa [mul_assoc, mul_left_comm _ δ, inv_mul_cancel₀ (by positivity), mul_one, mul_comm]

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Every coordinate of a uniform finite noise table is itself uniform.
This applies even when different cells use different table indices. -/
lemma marginal (i : I) (E : Fin (n + 1) → Prop) :
    mass uniform (fun a : Noises I n => E (a i)) = mass uniform E := by
  let H := {j : I // j ≠ i} → Fin (n + 1)
  let e : Noises I n ≃ Fin (n + 1) × H := Equiv.funSplitAt i _
  have cancel : (Fintype.card H : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold mass uniform
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Fintype.card_congr e,
    Fintype.card_prod, Nat.cast_mul, mul_inv]
  refine sum_congr rfl fun a _ => ?_
  have eq (h : H) : e.symm (a,h) i = a := congrArg Prod.fst (e.apply_symm_apply (a,h))
  simp only [eq, sum_const, card_univ, nsmul_eq_mul]
  split
  · rw [mul_left_comm, mul_inv_cancel₀ cancel, mul_one]
  · exact mul_zero _

/-- Enlarging an event can only increase its finite probability. -/
lemma mass_mono {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ a, 0 ≤ w a)
    {E F : Ω → Prop} (h : ∀ a, E a → F a) : mass w E ≤ mass w F := by
  refine sum_le_sum fun a _ => ?_
  split
  · rename_i he
    rw [ite_eq_left (h a he)]
  · split <;> simp [hw]

/-- The radius test is allowed at any value within `spread` of x.
This controls all column representatives together, and both heights
of a pair when their difference passes the small height cutoff. -/
def Near (i : I) (δ x spread radius : ℝ) (a : Noises I n) : Prop :=
  ∃ y, |x - y| ≤ spread ∧ Boundary δ y radius (a i)

theorem near_mass (n : ℕ) (i : I) (x : ℝ) {s r : ℝ}
    (hδ : 0 < δ) (hs : 0 ≤ s) (hr : 0 ≤ r) :
    mass uniform (Near (n := n) i δ x s r) ≤
      (2 * (s + r) + δ) / (δ * (n + 1 : ℝ)) := by
  refine le_trans ?_ (boundary_mass n x hδ (add_nonneg hs hr))
  rw [← marginal i]
  refine mass_mono (fun _ => by unfold uniform; positivity) ?_
  rintro a ⟨y,hxy,k,hk⟩
  refine ⟨k, ?_⟩
  obtain ⟨l,r⟩ := abs_le.mp hxy
  obtain ⟨l',r'⟩ := abs_le.mp hk
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Failure probability for one of the two randomly translated height
tilings, for all heights within 10⁻⁴ of one width of the chosen height. -/
theorem height_bad (i : I) (x : ℝ) (hδ : 0 < δ) (hn : 10000 ≤ n) :
    let width := δ * (n + 1 : ℝ)
    mass uniform (Near (n := n) i δ x (width / 10000) (width / 10)) ≤ 21 / 100 := by
  intro width
  have hw : 0 < width := by unfold width; positivity
  refine (near_mass n i x hδ (by positivity) (by positivity)).trans ?_
  rw [div_le_iff₀ hw]
  have fine : 10000 * δ ≤ width := by
    unfold width
    linarith only [mul_le_mul_of_nonneg_left
      (show (10000 : ℝ) ≤ n by exact_mod_cast hn) hδ.le,hδ]
  linarith only [fine,hw]

/-- Both endpoints pass one radial padding test except on mass at most
0.081. The two components may share the shift or use independent shifts. -/
theorem radial_bad (i j : I) (x y : ℝ) (hδ : 0 < δ) (hn : 10000 ≤ n) :
    let width := δ * (n + 1 : ℝ)
    mass uniform (fun a : Noises I n =>
      Near i δ x (width / 10000) (width / 50) a ∨
      Near j δ y (width / 10000) (width / 50) a) ≤ 81 / 1000 := by
  intro width
  have hw : 0 < width := by unfold width; positivity
  have fine : 10000 * δ ≤ width := by
    unfold width
    linarith only [mul_le_mul_of_nonneg_left
      (show (10000 : ℝ) ≤ n by exact_mod_cast hn) hδ.le,hδ]
  let E : Bool → Noises I n → Prop := fun b =>
    Near (if b then i else j) δ (if b then x else y) (width / 10000) (width / 50)
  have small (b : Bool) : mass uniform (E b) ≤ 81 / 2000 := by
    refine (near_mass n _ _ hδ (by positivity) (by positivity)).trans ?_
    rw [div_le_iff₀ hw]
    linarith only [fine,hw]
  refine (union_mass (fun _ => by unfold uniform; positivity) E ?_ small).trans ?_
  · rintro a (l | r)
    · exact ⟨true,l⟩
    · exact ⟨false,r⟩
  · norm_num

#print axioms boundary_count
#print axioms boundary_mass
#print axioms marginal
#print axioms mass_mono
#print axioms near_mass
#print axioms height_bad
#print axioms radial_bad

end GNRS.Column.Separation
