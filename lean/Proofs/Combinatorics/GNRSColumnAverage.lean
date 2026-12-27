import Proofs.Combinatorics.GNRSColumnExecution
import Proofs.Combinatorics.GNRSColumnSeparation
import Proofs.Combinatorics.SampledExtension

/-!
# Averaging the two systems over the finite execution trees

This is the averaging step in §3.2 and in the pinned `assembly.tex`.
The same law handles all ordered pairs. The schedule witnessing a
particular pair may vary, but the mixture is fixed before choosing it.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column
open MeasureTheory SimpleGraph Problem Trace Assembly Finset

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {d : V → V → ℝ} {H : V → ℝ}

/-- Mix existing finite laws with their original orientation. -/
def average {I : Type} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (L : I → Law V) :=
  Sampling.mixture w hw (fun _ => id) L

/-- A probability mixture preserves the three estimates. The quantifier
over the missing vertex stays inside each summand, including on null rows. -/
theorem Controlled.average_of {I : Type} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) (L : I → Law V) (ok : ∀ i, Controlled d H (L i)) :
    Controlled d H (average w hw L) := by
  have mean (a : ℝ) : ∑ i, w i * a = a := by rw [← sum_mul, hn, one_mul]
  have mass (x : V) : (average w hw L).oneMass x = ∑ i, w i * (L i).oneMass x := by
    simp only [Law.oneMass, average, Sampling.mixture, Function.comp_apply, id_eq,
      mul_sum, mul_ite, mul_zero]
    erw [Fintype.sum_sigma]
    rfl
  constructor
  · intro x y
    rw [mass, mass, ← sum_sub_distrib]
    simp_rw [← mul_sub, fun i => (ok i).height x y]
    exact mean _
  · intro x y
    rw [average, Sampling.cost_mixture]
    exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((ok i).upper x y) (hw i)).trans_eq
      (mean _)
  · intro x hx r hr
    have h := (sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_left ((ok i).union x hx r hr) (hw i)).trans_eq (mean _)
    simp only [average, Sampling.mixture, Function.comp_apply, id_eq]
    erw [Fintype.sum_sigma]
    simp only [mul_sum, mul_ite, mul_zero] at h
    exact h

/-- Uniformly average a nonempty finite list of scheduled laws. -/
def uniform {m : ℕ} (hm : 0 < m) (L : Fin m → Law V) : Law V :=
  average (fun _ => (m : ℝ)⁻¹) (fun _ => by positivity) L

theorem Controlled.uniform_of {m : ℕ} (hm : 0 < m) (L : Fin m → Law V)
    (ok : ∀ i, Controlled d H (L i)) : Controlled d H (uniform hm L) := by
  refine average_of _ _ ?_ _ ok
  have hn : (m : ℝ) ≠ 0 := by positivity
  simp [nsmul_eq_mul, hn]

theorem uniform_cost {m : ℕ} (hm : 0 < m) (L : Fin m → Law V) (x y : V) :
    (uniform hm L).cost x y = (∑ i, (L i).cost x y) / (m : ℝ) := by
  rw [uniform, average, Sampling.cost_mixture, ← mul_sum, div_eq_inv_mul]
  rfl

/-- Data of one system in one execution. Labels may have infinite
measure, while the induced cut law always has finite support. -/
structure Sample (G : SimpleGraph V) (l : V → V → ℝ) (o : V) where
  /-- The label space, which may depend on the random update history. -/
  Label : Type
  /-- Measurable events on the label space. -/
  measurable : MeasurableSpace Label
  /-- Active component relation of this execution. -/
  system : @System V Label measurable
  /-- The history, comparison and edge data used to bound its law. -/
  record : @System.Recorded V Label measurable system G l o

/-- Each schedule comes with its own finite outcome distribution.
The final two systems are indexed by the same outcome. -/
structure Batch (G : SimpleGraph V) (l : V → V → ℝ) (o : V) (m : ℕ) where
  /-- Branches of the finite execution tree in each schedule. -/
  Ω : Fin m → Type
  /-- Enumerations for finite averaging. -/
  finite : ∀ i, Fintype (Ω i)
  /-- Probabilities on these branches. -/
  w : ∀ i, Ω i → ℝ
  /-- All branch weights are nonnegative. -/
  pos : ∀ i j, 0 ≤ w i j
  /-- Each schedule has total weight one. -/
  norm : ∀ i, ∑ j : Ω i, w i j = 1
  /-- A is component-refined and B uses a single component. -/
  output : ∀ i, Ω i → Fin 2 → Sample G l o

attribute [instance] Sample.measurable Batch.finite

namespace Batch
variable [Fintype V] {m : ℕ} (B : Batch G l o m)

/-- Equal weights of schedules, then the conditional probabilities of
executions, then equal weights of the two final systems. -/
def law (hm : 0 < m) : Law V :=
  uniform hm fun i => average (B.w i) (B.pos i) fun j =>
    uniform (by decide : 0 < 2) fun s => (B.output i j s).system.law

theorem controlled (gc : G.Connected) (hl : Lengths G l) (hm : 0 < m) :
    Controlled (distance G l) (distance G l o) (B.law hm) := by
  apply Controlled.uniform_of
  intro i
  apply Controlled.average_of _ _ (B.norm i)
  intro j
  apply Controlled.uniform_of
  exact fun s => (B.output i j s).record.controlled gc hl

/-- Sum before the final factor of one half, in the units of the
separation certificates. -/
def both (i : Fin m) (j : B.Ω i) (x y : V) : ℝ :=
  ∑ s : Fin 2, (B.output i j s).system.law.cost x y

theorem cost (hm : 0 < m) (x y : V) :
    (B.law hm).cost x y = ((∑ i, ∑ j, B.w i j * B.both i j x y) / (m : ℝ)) / 2 := by
  rw [law, uniform_cost, div_right_comm]
  congr 1
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [average, Sampling.cost_mixture, sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [uniform_cost, ← mul_div_assoc]
  simp only [id_eq, Nat.cast_ofNat, both]

/-- Before taking the minimum with one, separation yields pb/(16m). -/
theorem lower {p b C M : ℝ} (S : Separation.Spacing m b C M) (hp : 0 < p)
    (trial : ∀ x y, 0 < distance G l x y → ∃ i,
      Separation.Trial (2 ^ m) p b C M (distance G l x y) (B.w i)
        (fun j => B.both i j x y)) (x y : V) :
    p * b / (16 * (m : ℝ)) * distance G l x y ≤ (B.law S.count).cost x y := by
  have h := Separation.lower (c := B.both) S hp B.pos B.norm
    (fun i j a b => sum_nonneg fun s _ => (B.output i j s).system.law.nonneg a b) trial x y
  rw [cost]
  refine le_trans ?_ (div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 2))
  exact le_of_eq (by ring)

#print axioms Controlled.average_of
#print axioms Controlled.uniform_of
#print axioms uniform_cost
#print axioms controlled
#print axioms cost
#print axioms lower

end Batch
end GNRS.Column
