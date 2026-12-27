import Proofs.Combinatorics.GNRSColumnSeparationGrid
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Adaptive finite choices

A finite random choice may depend on all previous choices, including
the labels at every column point. Its outcome type is always small,
even for hosts with vertices in a higher universe. We only sum real
masses of finite events. No measurability of a map into a function
space is required.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column
open Finset Separation

/-- A finite probability distribution presented by an explicit sampler. -/
structure Draw (X : Type*) where
  Ω : Type
  finite : Fintype Ω
  w : Ω → ℝ
  pos : ∀ a, 0 ≤ w a
  norm : ∑ a, w a = 1
  out : Ω → X

attribute [instance] Draw.finite

namespace Draw
variable {X Y : Type*}

/-- The event can inspect the entire sampled object. -/
def prob (A : Draw X) (E : X → Prop) := mass A.w (fun a => E (A.out a))

/-- Use a finite native table by numbering all its rows. -/
def ofWeights [Fintype X] (w : X → ℝ) (pos : ∀ i, 0 ≤ w i) (norm : ∑ i, w i = 1) :
    Draw X where
  Ω := Fin (Fintype.card X)
  finite := inferInstance
  w i := w ((Fintype.equivFin X).symm i)
  pos _ := pos _
  norm := ((Fintype.equivFin X).symm.sum_comp w).trans norm
  out := (Fintype.equivFin X).symm

lemma prob_ofWeights [Fintype X] (w : X → ℝ) (pos : ∀ i, 0 ≤ w i)
    (norm : ∑ i, w i = 1) (E : X → Prop) :
    (ofWeights w pos norm).prob E = mass w E :=
  (Fintype.equivFin X).symm.sum_comp (fun i => if E i then w i else 0)

/-- A deterministic choice occupies a single row. -/
def pure (x : X) : Draw X where
  Ω := Unit
  finite := inferInstance
  w _ := 1
  pos _ := zero_le_one
  norm := by simp
  out _ := x

lemma prob_pure (x : X) (E : X → Prop) :
    (pure x).prob E = if E x then 1 else 0 := by
  change (∑ _ : Unit, if E x then (1 : ℝ) else 0) = _
  simp

variable (A : Draw X)

/-- Relabel the output, keeping the same sample space. -/
def map (f : X → Y) : Draw Y := ⟨A.Ω, A.finite, A.w, A.pos, A.norm, f ∘ A.out⟩

lemma prob_map (f : X → Y) (E : Y → Prop) :
    (A.map f).prob E = A.prob (fun x => E (f x)) := rfl

lemma prob_nonneg (E : X → Prop) : 0 ≤ A.prob E := by
  unfold prob mass
  refine sum_nonneg fun i _ => ?_
  split
  · exact A.pos i
  · exact le_rfl

lemma prob_le_one (E : X → Prop) : A.prob E ≤ 1 :=
  by
    unfold prob mass
    refine (sum_le_sum ?_).trans_eq A.norm
    intro i _
    split
    · exact le_rfl
    · exact A.pos i

lemma prob_mono {E F : X → Prop} (h : ∀ x, E x → F x) : A.prob E ≤ A.prob F :=
  mass_mono A.pos (fun _ => h _)

lemma prob_all {E : X → Prop} (h : ∀ x, E x) : A.prob E = 1 := by
  simp only [prob, mass, h, ↓reduceIte, A.norm]

lemma prob_none {E : X → Prop} (h : ∀ x, ¬ E x) : A.prob E = 0 := by
  simp only [prob, mass, h, ↓reduceIte, sum_const_zero]

variable (B : X → Draw Y)

/-- Include all children, with weight equal to the product of the
current branch probability and the conditional child probability. -/
def bind : Draw Y where
  Ω := Σ a : A.Ω, (B (A.out a)).Ω
  finite := inferInstance
  w i := A.w i.1 * (B (A.out i.1)).w i.2
  pos i := mul_nonneg (A.pos _) ((B _).pos _)
  norm := by
    rw [Fintype.sum_sigma]
    simp only [← mul_sum, Draw.norm, mul_one]
  out i := (B (A.out i.1)).out i.2

/-- Condition on the first row. The second sample space may depend
on that row, including its cardinality. -/
lemma prob_bind (E : Y → Prop) :
    (A.bind B).prob E = ∑ a, A.w a * (B (A.out a)).prob E := by
  simp only [prob, mass, bind, mul_sum, mul_ite, mul_zero]
  erw [Fintype.sum_sigma]
  rfl

/-- Average a uniform upper bound over different conditional laws. -/
lemma bind_upper {E : Y → Prop} {t : ℝ} (bound : ∀ x, (B x).prob E ≤ t) :
    (A.bind B).prob E ≤ t := by
  rw [prob_bind]
  calc
    _ ≤ ∑ a, A.w a * t := sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (bound _) (A.pos a)
    _ = t := by rw [← sum_mul, A.norm, one_mul]

/-- On a bad first draw, the second draw can cost at most one. -/
lemma prob_bind_le (E : Y → Prop) (bad : X → Prop) {t : ℝ} (ht : 0 ≤ t)
    (bound : ∀ x, ¬ bad x → (B x).prob E ≤ t) :
    (A.bind B).prob E ≤ A.prob bad + t := by
  rw [prob_bind]
  calc
    _ ≤ ∑ a, ((if bad (A.out a) then A.w a else 0) + A.w a * t) := by
      refine sum_le_sum fun a _ => ?_
      split
      · exact (mul_le_of_le_one_right (A.pos a) ((B _).prob_le_one E)).trans
          (le_add_of_nonneg_right (mul_nonneg (A.pos a) ht))
      · rename_i good
        rw [zero_add]
        exact mul_le_mul_of_nonneg_left (bound _ good) (A.pos a)
    _ = _ := by rw [sum_add_distrib, ← sum_mul, A.norm, one_mul]; rfl

/-- A successful first choice is followed by conditional probability
at least p. Other branches are harmless by nonnegativity. -/
lemma prob_bind_ge (E : Y → Prop) (good : X → Prop) {p : ℝ}
    (gain : ∀ x, good x → p ≤ (B x).prob E) :
    p * A.prob good ≤ (A.bind B).prob E := by
  rw [prob_bind, prob, mass, mul_sum]
  refine sum_le_sum fun a _ => ?_
  split
  · rename_i ok
    rw [mul_comm p]
    exact mul_le_mul_of_nonneg_left (gain _ ok) (A.pos a)
  · rw [mul_zero]
    exact mul_nonneg (A.pos _) ((B _).prob_nonneg _)

/-- Linear comparisons of two events are stable under conditioning. -/
lemma bind_compare {E F : Y → Prop} {p : ℝ}
    (gain : ∀ x, p * (B x).prob E ≤ (B x).prob F) :
    p * (A.bind B).prob E ≤ (A.bind B).prob F := by
  rw [prob_bind, prob_bind, mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (gain _) (A.pos a)

#print axioms prob_ofWeights
#print axioms prob_pure
#print axioms prob_map
#print axioms prob_nonneg
#print axioms prob_le_one
#print axioms prob_mono
#print axioms prob_all
#print axioms prob_none
#print axioms bind
#print axioms prob_bind
#print axioms bind_upper
#print axioms prob_bind_le
#print axioms prob_bind_ge
#print axioms bind_compare

end Draw
end GNRS.Column
