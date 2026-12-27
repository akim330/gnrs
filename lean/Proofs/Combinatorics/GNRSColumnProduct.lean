import Proofs.Combinatorics.GNRSColumnAdaptive
import Proofs.Combinatorics.GNRSColumnChartTable
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Finite products of component laws

The number of cells and interpolation slots can vary by component.
Each component keeps its own finite outcome type. The marginal proof
inserts one event factor in Mathlib's `Fintype.prod_sum`. This avoids
a factor counting all components in the failure probability.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Draw
open Finset Separation

variable {I : Type*} [Fintype I] {X : I → Type*}

/-- Joint weights on tuples of potentially different finite types. -/
def prodWeight (A : ∀ i, Draw (X i)) (z : ∀ i, (A i).Ω) : ℝ :=
  ∏ i, (A i).w (z i)

lemma prod_nonneg (A : ∀ i, Draw (X i)) (z : ∀ i, (A i).Ω) :
    0 ≤ prodWeight A z :=
  Finset.prod_nonneg fun i _ => (A i).pos _

lemma prod_total (A : ∀ i, Draw (X i)) : ∑ z, prodWeight A z = 1 := by
  unfold prodWeight
  rw [← Fintype.prod_sum (fun i => (A i).w)]
  simp only [Draw.norm,prod_const_one]

/-- Independent simultaneous draws, reindexed to keep a small sample space.
With no components this is the unique empty tuple. -/
def product (A : ∀ i, Draw (X i)) : Draw (∀ i, X i) :=
  (ofWeights _ (prod_nonneg A) (prod_total A)).map fun z i => (A i).out (z i)

/-- Every actual output has one component row at every index. -/
lemma product_out (A : ∀ i, Draw (X i)) (a : (product A).Ω) :
    ∃ z : ∀ i, (A i).Ω, (product A).out a = fun i => (A i).out (z i) :=
  ⟨(Fintype.equivFin (∀ i, (A i).Ω)).symm a,rfl⟩

/-- The probability of an event in one coordinate is unchanged by
sampling all the other coordinates. -/
theorem marginal (A : ∀ i, Draw (X i)) (i : I) (E : X i → Prop) :
    (product A).prob (fun z => E (z i)) = (A i).prob E := by
  let f (j : I) (x : (A j).Ω) : ℝ :=
    if h : j = i then (if E (h ▸ (A j).out x) then (A j).w x else 0)
    else (A j).w x
  have one (j : I) (hj : j ≠ i) (x : (A j).Ω) : f j x = (A j).w x :=
    dite_eq_right hj
  rw [product,prob_map,prob_ofWeights]
  calc
    _ = ∑ z : ∀ j, (A j).Ω, ∏ j, f j (z j) := by
      refine sum_congr rfl fun z _ => ?_
      change (if E ((A i).out (z i)) then prodWeight A z else 0) = _
      unfold prodWeight
      rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ
        (fun j => f j (z j)) (mem_univ i)]
      have other : ∏ j ∈ univ.erase i, f j (z j) =
          ∏ j ∈ univ.erase i, (A j).w (z j) :=
        prod_congr rfl fun j hj => one j (mem_erase.mp hj).1 _
      rw [other]
      simp only [f,dite_eq_left rfl,ite_mul,zero_mul]
    _ = ∏ j, ∑ x, f j x := (Fintype.prod_sum f).symm
    _ = _ := by
      rw [prod_eq_single i]
      · simp only [f,dite_eq_left rfl,prob,mass]
      · intro j _ hj
        simp only [one j hj,Draw.norm]
      · simp

variable (I : Type*) [Fintype I] [DecidableEq I]

/-- One uniform table for a component, or a pair of random shifts. -/
def noise (n : ℕ) : Draw (Noises I n) :=
  ofWeights Separation.uniform (fun _ => by unfold Separation.uniform; positivity)
    (Competition.normalized I n)

theorem noise_prob (n : ℕ) (E : Noises I n → Prop) :
    (noise I n).prob E = mass Separation.uniform E := prob_ofWeights ..

/-- Independent coins for cells and groups. -/
def coins : Draw (I → Bool) :=
  ofWeights coinWeight (fun _ => by unfold coinWeight; positivity) (coin_total I)

theorem coin_event (S : Finset I) (v : I → Bool) {n : ℕ} (count : S.card ≤ n) :
    ((2 : ℝ)^n)⁻¹ ≤ (coins I).prob (fun z => ∀ i ∈ S, z i = v i) := by
  rw [coins,prob_ofWeights]
  exact coin_gain _ S v count fun _ h => h

variable {Y Z : Type*} (A : Draw Y)

lemma prob_out {E : Y → Prop} (all : ∀ a, E (A.out a)) : A.prob E = 1 := by
  simp only [prob,mass,all,↓reduceIte,A.norm]

lemma prob_not (E : Y → Prop) : A.prob (fun y => ¬ E y) = 1 - A.prob E := by
  apply eq_sub_of_add_eq
  rw [prob,prob,mass,mass,← sum_add_distrib]
  refine Eq.trans (sum_congr rfl ?_) A.norm
  intro i _
  by_cases h : E (A.out i) <;> simp [h]

lemma prob_union (E F : Y → Prop) :
    A.prob (fun y => E y ∨ F y) ≤ A.prob E + A.prob F := by
  simp only [prob,mass,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases h : E (A.out i) <;> by_cases k : F (A.out i) <;> simp [h,k,A.pos]

/-- Average a uniform lower bound. -/
lemma bind_lower (B : Y → Draw Z) {E : Z → Prop} {t : ℝ}
    (bound : ∀ x, t ≤ (B x).prob E) : t ≤ (A.bind B).prob E := by
  rw [prob_bind]
  calc
    t = ∑ a, A.w a * t := by rw [← sum_mul,A.norm,one_mul]
    _ ≤ _ := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (bound _) (A.pos a)

#print axioms prod_nonneg
#print axioms prod_total
#print axioms product
#print axioms product_out
#print axioms marginal
#print axioms noise_prob
#print axioms coin_event
#print axioms prob_out
#print axioms prob_not
#print axioms prob_union
#print axioms bind_lower
end GNRS.Column.Draw
