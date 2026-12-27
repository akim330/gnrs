import Proofs.Combinatorics.GNRSColumnSeparation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Fin

/-!
# One-step chart persistence from fresh finite noises

See the comparison lemma in the pinned `interpolation.tex`. A direct
two-point estimate suffices. A change of selected name between the
center and a point in the ball forces two candidate values to be close
at the center, because both the selected function and that point's
candidate have bounded variation from the center. No count of points,
paths or winner changes is needed.

Each pair of names can use a different independent noise coordinate.
We prove the small interval estimate by counting the extreme successful
grid indices after fixing all other coordinates. For the clipped fields,
`GNRSColumnChartCompetition` uses fresh coordinates for the candidate
pairs, and `GNRSColumnChartPersistence` gives the whole-ball bounds.
-/

noncomputable section
namespace GNRS.Column.Separation
open Finset
open scoped Classical

variable {n : ℕ} {δ t q η : ℝ}

/-- A set of grid points of diameter at most 2t has at most
1 + 2t/δ indices. Endpoints and equalities are included. -/
lemma grid_count (S : Finset (Fin (n + 1))) (hδ : 0 < δ) (ht : 0 ≤ t)
    (small : ∀ i ∈ S, ∀ j ∈ S, δ * ((i.val : ℝ) - j.val) ≤ 2 * t) :
    δ * (S.card : ℝ) ≤ 2 * t + δ := by
  rcases S.eq_empty_or_nonempty with he | hn
  · rw [he, card_empty, Nat.cast_zero, mul_zero]
    positivity
  let a := S.min' hn
  let b := S.max' hn
  have ma : a ∈ S := S.min'_mem _
  have mb : b ∈ S := S.max'_mem _
  have cover : S ⊆ Icc a b := fun i hi =>
    mem_Icc.mpr ⟨S.min'_le i hi, S.le_max' i hi⟩
  have count := card_le_card cover
  rw [Fin.card_Icc] at count
  have ab : a.val ≤ b.val := (mem_Icc.mp (cover mb)).1
  have hc : (S.card : ℝ) + (a.val : ℝ) ≤ (b.val : ℝ) + 1 := by
    exact_mod_cast (show S.card + a.val ≤ b.val + 1 from by omega)
  linarith only [small b mb a ma, mul_le_mul_of_nonneg_left hc hδ.le]

/-- Assignments of all the fresh grid noises at one step. Different
coordinates may use different spacings with the same number of grid
points. -/
abbrev Noises (I : Type*) (n : ℕ) := I → Fin (n + 1)

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Equal probability of every assignment. -/
def uniform {Ω : Type*} [Fintype Ω] (_ : Ω) := (Fintype.card Ω : ℝ)⁻¹

/-- Two assignments agree except possibly at coordinate i. -/
def Off (i : I) (a b : Noises I n) : Prop := ∀ j, j ≠ i → a j = b j

/-- In a comparison the later atom has one fresh additive noise, with
either sign. Its intercept can depend arbitrarily on other coordinates.
The width q lower bounds the noise interval and η bounds the grid step. -/
def Fresh (q η : ℝ) (f : Noises I n → ℝ) : Prop :=
  ∃ (i : I) (δ : ℝ), 0 < δ ∧ δ ≤ η ∧ q ≤ δ * n ∧
    ∀ a b, Off i a b → δ * (((a i).val : ℝ) - (b i).val) ≤ |f a - f b|

omit [Fintype I] [DecidableEq I] in
/-- Atoms with a signed fresh shift have the required spacing. -/
lemma fresh_shift (i : I) (f g : Noises I n → ℝ) (hδ : 0 < δ) (mesh : δ ≤ η)
    (width : q ≤ δ * n) (independent : ∀ a b, Off i a b → g a = g b)
    (shift : (∀ a, f a = g a + δ * (a i).val) ∨ (∀ a, f a = g a - δ * (a i).val)) :
    Fresh q η f := by
  refine ⟨i, δ, hδ, mesh, width, ?_⟩
  intro a b eq
  rcases shift with plus | minus
  · rw [plus,plus,independent a b eq]
    exact le_trans (by linarith) (le_abs_self _)
  · rw [minus,minus,independent a b eq]
    exact le_trans (by linarith) (neg_le_abs _)

/-- Split off one coordinate and average over the other noises. Even
adaptively chosen intercepts are permitted if the fresh spacing holds
on each fiber. -/
lemma near_tie {f : Noises I n → ℝ} (fresh : Fresh q η f) (hq : 0 < q) (ht : 0 ≤ t) :
    mass uniform (fun a => |f a| ≤ t) ≤ (2 * t + η) / q := by
  obtain ⟨i,δ,hδ,mesh,width,space⟩ := fresh
  let H := {j : I // j ≠ i} → Fin (n + 1)
  let e : Noises I n ≃ Fin (n + 1) × H := Equiv.funSplitAt i _
  let hit := fun a : Noises I n => if |f a| ≤ t then (1 : ℝ) else 0
  have fiber (h : H) :
      ∑ k : Fin (n + 1), hit (e.symm (k,h)) ≤ (n + 1 : ℝ) * ((2 * t + η) / q) := by
    let S := univ.filter (fun k : Fin (n + 1) => |f (e.symm (k,h))| ≤ t)
    have count : (∑ k, hit (e.symm (k,h))) = (S.card : ℝ) := by
      simp [hit, S]
    rw [count, ← mul_div_assoc, le_div_iff₀ hq]
    have small : δ * (S.card : ℝ) ≤ 2 * t + δ := by
      apply grid_count S hδ ht
      intro a ha b hb
      have same : Off i (e.symm (a,h)) (e.symm (b,h)) := by
        intro j hj
        exact congrFun (congrArg Prod.snd
          (e.apply_symm_apply (a,h))) ⟨j,hj⟩ |>.trans
          (congrFun (congrArg Prod.snd (e.apply_symm_apply (b,h))) ⟨j,hj⟩).symm
      have aa : e.symm (a,h) i = a := congrArg Prod.fst (e.apply_symm_apply (a,h))
      have bb : e.symm (b,h) i = b := congrArg Prod.fst (e.apply_symm_apply (b,h))
      have gap := space _ _ same
      rw [aa,bb] at gap
      exact gap.trans ((abs_sub _ _).trans (by
        linarith only [(mem_filter.mp ha).2,(mem_filter.mp hb).2]))
    have hη : 0 ≤ η := hδ.le.trans mesh
    linarith only [mul_le_mul_of_nonneg_left width (Nat.cast_nonneg (α := ℝ) S.card),
      mul_le_mul_of_nonneg_left (small.trans (add_le_add_right mesh _))
        (Nat.cast_nonneg (α := ℝ) n), ht, hη]
  have raw : (∑ a, hit a) ≤ (Fintype.card (Noises I n) : ℝ) * ((2 * t + η) / q) := by
    rw [← e.symm.sum_comp hit, Fintype.sum_prod_type_right, Fintype.card_congr e,
      Fintype.card_prod, Fintype.card_fin]
    refine (sum_le_sum (fun h _ => fiber h)).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  have eq : mass uniform (fun a => |f a| ≤ t) =
      (Fintype.card (Noises I n) : ℝ)⁻¹ * ∑ a, hit a := by
    rw [mass, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    unfold uniform hit
    split <;> simp_all only [mul_one, mul_zero]
  have pos : 0 < (Fintype.card (Noises I n) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  rw [eq, inv_mul_le_iff₀ pos]
  exact raw

/-- Finite union bound, allowing dependent failures and shared coins. -/
theorem union_mass {Ω J : Type*} [Fintype Ω] [Fintype J] {w : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) {bad : Ω → Prop} (events : J → Ω → Prop)
    (cover : ∀ ω, bad ω → ∃ j, events j ω) {p : ℝ}
    (est : ∀ j, mass w (events j) ≤ p) :
    mass w bad ≤ (Fintype.card J : ℝ) * p := by
  calc
    _ ≤ ∑ j, mass w (events j) := by
      unfold mass
      rw [sum_comm]
      refine sum_le_sum fun ω _ => ?_
      have nn (j : J) (_ : j ∈ univ) : 0 ≤ if events j ω then w ω else 0 := by
        split <;> simp [hw]
      split
      · rename_i h
        obtain ⟨j,hj⟩ := cover ω h
        simpa only [ite_eq_left hj] using single_le_sum nn (mem_univ j)
      · exact sum_nonneg nn
    _ ≤ ∑ _ : J, p := sum_le_sum fun j _ => est j
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- If a selected formula changes names, two *distinct* candidates
at the center must be close. Even if there are ties, the exact same
implication holds for every way of resolving them. -/
theorem changed {J X : Type*} (A : J → X → ℝ) (winner : X → J) (x y : X)
    (ne : winner x ≠ winner y) (candidate : |A (winner y) y - A (winner y) x| ≤ t)
    (variation : |A (winner y) y - A (winner x) x| ≤ t) :
    ∃ i j, i ≠ j ∧ |A i x - A j x| ≤ 2 * t := by
  refine ⟨winner x, winner y, ne, ?_⟩
  obtain ⟨l,r⟩ := abs_le.mp candidate
  obtain ⟨l',r'⟩ := abs_le.mp variation
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Conditional probability of a chart split on the entire ball.
The type X can be any set of points reached by permitted short paths.
Use t = Lρ for the variation bounds. The exponent n controls the number
of intervals in each fresh grid, independently of the number of atoms.
The initial normalization is uniform over the complete noise family I. -/
theorem split_probability {J X : Type*} [Fintype J]
    (A : Noises I n → J → X → ℝ) (winner : Noises I n → X → J) (x : X)
    {bad : Noises I n → Prop} (split : ∀ a, bad a → ∃ y, winner a x ≠ winner a y)
    (candidate : ∀ a i y, |A a i y - A a i x| ≤ t)
    (variation : ∀ a y, |A a (winner a y) y - A a (winner a x) x| ≤ t)
    (ht : 0 ≤ t) (hq : 0 < q) (hη : 0 ≤ η)
    (fresh : ∀ i j, i ≠ j → Fresh q η (fun a => A a i x - A a j x)) :
    mass uniform bad ≤ (Fintype.card J : ℝ)^2 * (4 * t + η) / q := by
  let E (ij : J × J) (a : Noises I n) := ij.1 ≠ ij.2 ∧ |A a ij.1 x - A a ij.2 x| ≤ 2 * t
  have cover (a : Noises I n) (ha : bad a) : ∃ ij, E ij a := by
    obtain ⟨y,ne⟩ := split a ha
    obtain ⟨i,j,h⟩ := changed (A a) (winner a) x y ne (candidate a _ y) (variation a y)
    exact ⟨(i,j),h⟩
  have est (ij : J × J) : mass uniform (E ij) ≤ (4 * t + η) / q := by
    by_cases eq : ij.1 = ij.2
    · simp [mass,E,eq]
      positivity
    · have h := near_tie (fresh _ _ eq) hq (show 0 ≤ 2 * t by positivity)
      rw [show 2 * (2 * t) = 4 * t by ring] at h
      simpa only [E,eq,ne_eq,not_false_eq_true,true_and] using h
  refine (union_mass (fun a => by unfold uniform; positivity) E cover est).trans_eq ?_
  rw [Fintype.card_prod, Nat.cast_mul, pow_two, mul_div_assoc]

#print axioms grid_count
#print axioms fresh_shift
#print axioms near_tie
#print axioms union_mass
#print axioms changed
#print axioms split_probability

end GNRS.Column.Separation
