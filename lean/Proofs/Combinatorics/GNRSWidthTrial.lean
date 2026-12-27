import Proofs.Combinatorics.GNRSWidthJoin

/-!
# Finite random assignments

A stage stores a finite probability space and its output. The
output type can be a family of laws, whose row types need not
coincide at different outcomes. Fresh draws are composed by the
finite dependent sum formula. Every outcome is chosen with positive
probability, so almost-sure conditions are ordinary universal ones.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Finset

/-- Finite random output, keeping the sample indices explicit. -/
structure Trial (α : Type*) where
  Ω : Type
  finite : Fintype Ω
  w : Ω → ℝ
  pos : ∀ i, 0 < w i
  total : ∑ i, w i = 1
  val : Ω → α

attribute [instance] Trial.finite

namespace Trial

variable {α β : Type*} (P : Trial α) {f g : α → ℝ} {c : ℝ}

/-- Expectation of a real test of the output. -/
def E (f : α → ℝ) : ℝ := ∑ i, P.w i * f (P.val i)

/-- A property of all realizations. -/
def All (p : α → Prop) : Prop := ∀ i, p (P.val i)

theorem congr (h : P.All fun x => f x = g x) : P.E f = P.E g :=
  sum_congr rfl fun i _ => congrArg (P.w i * ·) (h i)

theorem mono (h : P.All fun x => f x ≤ g x) : P.E f ≤ P.E g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (P.pos i).le

@[simp] theorem const (c : ℝ) : P.E (fun _ => c) = c := by
  rw [E, ← sum_mul, P.total, one_mul]

theorem le (h : P.All fun x => c ≤ f x) : c ≤ P.E f :=
  (P.const c).symm.trans_le (P.mono h)

theorem eq (h : P.All fun x => f x = c) : P.E f = c :=
  (P.congr h).trans (P.const c)

theorem plus (f g : α → ℝ) : P.E (fun x => f x + g x) = P.E f + P.E g := by
  simp only [E, mul_add, sum_add_distrib]

theorem minus (f g : α → ℝ) : P.E (fun x => f x - g x) = P.E f - P.E g := by
  simp only [E, mul_sub, sum_sub_distrib]

theorem smul (c : ℝ) (f : α → ℝ) : P.E (fun x => c * f x) = c * P.E f := by
  rw [E, E, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem sum {I : Type*} (s : Finset I) (f : I → α → ℝ) :
    P.E (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, P.E (f i) := by
  simp only [E, mul_sum]
  rw [sum_comm]

theorem abs_le (f : α → ℝ) : |P.E f| ≤ P.E (fun x => |f x|) := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul, abs_of_pos (P.pos i)]

/-- Deterministic output. -/
def fixed (x : α) : Trial α where
  Ω := Unit
  finite := inferInstance
  w _ := 1
  pos _ := one_pos
  total := by simp
  val _ := x

@[simp] theorem fixed_E (x : α) (f : α → ℝ) : (fixed x).E f = f x := by
  change (∑ _ : Unit, 1 * f x) = f x
  simp

/-- Deterministic postprocessing. -/
def map (f : α → β) : Trial β where
  Ω := P.Ω
  finite := P.finite
  w := P.w
  pos := P.pos
  total := P.total
  val i := f (P.val i)

theorem map_E (f : α → β) (g : β → ℝ) : (P.map f).E g = P.E (fun x => g (f x)) := rfl

/-- One further fresh trial, allowed to depend on the old realization. -/
def bind (Q : α → Trial β) : Trial β where
  Ω := Σ i, (Q (P.val i)).Ω
  finite := inferInstance
  w z := P.w z.1 * (Q (P.val z.1)).w z.2
  pos z := mul_pos (P.pos _) ((Q _).pos _)
  total := by
    rw [Fintype.sum_sigma]
    simp only [← mul_sum, Trial.total, mul_one]
  val z := (Q (P.val z.1)).val z.2

theorem bind_E (Q : α → Trial β) (f : β → ℝ) :
    (P.bind Q).E f = P.E (fun x => (Q x).E f) := by
  simp only [E, bind, mul_sum, mul_assoc]
  erw [Fintype.sum_sigma]

theorem bind_all {Q : α → Trial β} {p : β → Prop}
    (h : P.All fun x => (Q x).All p) : (P.bind Q).All p := by
  rintro ⟨i, j⟩
  exact h i j

/-- Conditional Jensen for the finite composition. -/
theorem bind_abs {Q : α → Trial β} {g : β → ℝ}
    (h : P.All fun x => (Q x).E g = f x) :
    P.E (fun x => |f x|) ≤ (P.bind Q).E (fun x => |g x|) := by
  rw [bind_E]
  apply P.mono
  intro i
  rw [← h i]
  exact (Q _).abs_le _

#print axioms congr
#print axioms mono
#print axioms const
#print axioms le
#print axioms eq
#print axioms plus
#print axioms minus
#print axioms smul
#print axioms sum
#print axioms abs_le
#print axioms fixed_E
#print axioms map_E
#print axioms bind_E
#print axioms bind_all
#print axioms bind_abs

end Trial
end GNRS.Width
