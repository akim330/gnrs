import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite random scalar functions

Use one finite sample space for the entire vector of vertex values.
For §§9–11 of `Research/GNRSChangingLengths.md` a lower bound on the
expected absolute difference is useful even after an arbitrary offset.
This strengthened form persists when another independent random function
is added. Sample spaces live in `Type`, as in `GNRS.Assembly.Law`. For
a larger finite index type use `Draw.reindex`.
-/

noncomputable section
namespace GNRS

/-- A finite probability law on real-valued functions. -/
structure Draw (V : Type*) where
  Ω : Type
  finite : Fintype Ω
  w : Ω → ℝ
  pos : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  f : Ω → V → ℝ

attribute [instance] Draw.finite

namespace Draw
open Finset

variable {V : Type*} (P : Draw V) {v z : V} {d t : ℝ}

/-- Vertex expectations. -/
def mean (v : V) := ∑ i, P.w i * P.f i v

/-- Absolute difference in the presence of an additional fixed offset. -/
def spread (v z : V) (t : ℝ) := ∑ i, P.w i * |t + (P.f i v - P.f i z)|

/-- Expected absolute difference. -/
def variation (v z : V) := P.spread v z 0

/-- Lower bound surviving an arbitrary offset. -/
def Gain (v z : V) (d : ℝ) : Prop := ∀ t, d ≤ P.spread v z t

lemma variation_eq (v z : V) :
    P.variation v z = ∑ i, P.w i * |P.f i v - P.f i z| := by
  simp only [variation, spread, zero_add]

lemma spread_nonneg (v z : V) (t : ℝ) : 0 ≤ P.spread v z t :=
  sum_nonneg fun i _ => mul_nonneg (P.pos i) (abs_nonneg _)

lemma gain_zero (v z : V) : P.Gain v z 0 := P.spread_nonneg v z

lemma Gain.mono {P : Draw V} (h : P.Gain v z d) (ht : t ≤ d) : P.Gain v z t :=
  fun b => ht.trans (h b)

lemma Gain.variation {P : Draw V} (h : P.Gain v z d) : d ≤ P.variation v z := h 0

/-- The motion of the mean is bounded by the expected absolute motion. -/
lemma mean_bound (v z : V) : |P.mean v - P.mean z| ≤ P.variation v z := by
  rw [variation_eq, mean, mean, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [← mul_sub, abs_mul, abs_of_nonneg (P.pos i)]

lemma mean_zero (hv : ∀ i, P.f i v = 0) : P.mean v = 0 := by simp [mean, hv]

lemma variation_le (hv : ∀ i, |P.f i v - P.f i z| ≤ d) : P.variation v z ≤ d := by
  rw [variation_eq]
  exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv i) (P.pos i)).trans_eq
    (by rw [← sum_mul, P.total, one_mul])

lemma variation_zero (he : ∀ i, P.f i v = P.f i z) : P.variation v z = 0 := by
  simp only [variation_eq, he, sub_self, abs_zero, mul_zero, sum_const_zero]

/-- A deterministic vector, including the all-zero vector for an empty sum. -/
def fixed (g : V → ℝ) : Draw V where
  Ω := Unit
  finite := inferInstance
  w _ := 1
  pos _ := zero_le_one
  total := by simp
  f _ := g

lemma fixed_mean (g : V → ℝ) (v : V) : (fixed g).mean v = g v := by
  change (∑ _ : Unit, (1 : ℝ) * g v) = _
  simp

lemma fixed_spread (g : V → ℝ) (v z : V) (t : ℝ) :
    (fixed g).spread v z t = |t + (g v - g z)| := by
  change (∑ _ : Unit, (1 : ℝ) * |t + (g v - g z)|) = _
  simp

/-- Reindex a law from any universe without changing the values of any
row, their expected values, or any of the absolute-difference estimates. -/
theorem reindex {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ht : ∑ i, w i = 1) (f : ι → V → ℝ) :
    ∃ P : Draw V, (∀ v, P.mean v = ∑ i, w i * f i v) ∧
      (∀ v z t, P.spread v z t = ∑ i, w i * |t + (f i v - f i z)|) ∧
      ∀ r, ∃ i, P.f r = f i := by
  let e := (Fintype.equivFin ι).symm
  let P : Draw V := {
    Ω := Fin (Fintype.card ι)
    finite := inferInstance
    w := fun i => w (e i)
    pos := fun i => hw (e i)
    total := (e.sum_comp w).trans ht
    f := fun i => f (e i) }
  exact ⟨P, fun v => e.sum_comp (fun i => w i * f i v),
    fun v z t => e.sum_comp (fun i => w i * |t + (f i v - f i z)|),
    fun i => ⟨e i, rfl⟩⟩

#print axioms variation_eq
#print axioms spread_nonneg
#print axioms gain_zero
#print axioms Gain.mono
#print axioms Gain.variation
#print axioms mean_bound
#print axioms mean_zero
#print axioms variation_le
#print axioms variation_zero
#print axioms fixed_mean
#print axioms fixed_spread
#print axioms reindex

end Draw
end GNRS
