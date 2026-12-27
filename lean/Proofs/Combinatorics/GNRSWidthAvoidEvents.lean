import Proofs.Combinatorics.GNRSWidthIndependent
import Proofs.Combinatorics.GNRSWidthAvoidMoving
import Proofs.Combinatorics.GNRSWidthRounding

/-!
# Event estimates and conversion to threshold gaps

The finite trials in `sub:widthsep` and `sub:widthbag` are ordered as
partition first, then fresh coefficients. A probability conditional on a
good partition can be used without normalizing or dividing by a random
mass. Near and far tests share the same partition event.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Finset Assembly

namespace Trial

variable {α β : Type*} (P : Trial α) {p q : α → Prop} {c d : ℝ}

/-- Probability as the expectation of a zero-one scalar. -/
def chance (p : α → Prop) : ℝ := P.E (fun x => if p x then 1 else 0)

theorem chance_nonneg (p : α → Prop) : 0 ≤ P.chance p := by
  apply P.le
  intro i
  split <;> simp

theorem chance_mono (h : P.All fun x => p x → q x) : P.chance p ≤ P.chance q := by
  apply P.mono
  intro i
  split
  · rename_i hp
    rw [ite_eq_left (h i hp)]
  · split <;> simp

theorem chance_one (p : α → Prop) {i : P.Ω} (h : p (P.val i)) : P.w i ≤ P.chance p := by
  have nn (j : P.Ω) (_ : j ∈ univ) : 0 ≤ P.w j * (if p (P.val j) then (1:ℝ) else 0) :=
    mul_nonneg (P.pos j).le (by split <;> simp)
  unfold chance E
  simpa only [ite_eq_left h, mul_one] using single_le_sum nn (mem_univ i)

/-- One trial, two events with no independence assumption. -/
theorem chance_both {r : α → Prop} (hp : c ≤ P.chance p) (hq : d ≤ P.chance q)
    (cover : P.All fun x => p x → q x → r x) :
    c + d - 1 ≤ P.chance r := by
  refine (sub_le_sub_right (add_le_add hp hq) _).trans ?_
  have eq : P.chance p + P.chance q - 1 =
      P.E (fun x => (if p x then 1 else 0) + (if q x then 1 else 0) - 1) := by
    rw [Trial.minus, Trial.plus, Trial.const]
    rfl
  rw [eq]
  apply P.mono
  intro i
  by_cases a : p (P.val i)
  · by_cases b : q (P.val i)
    · simp [a,b,cover i a b]
    · simp only [ite_eq_left a, ite_eq_right b]
      split <;> norm_num
  · simp only [ite_eq_right a]
    split <;> split <;> norm_num

theorem chance_map (f : α → β) (p : β → Prop) :
    (P.map f).chance p = P.chance (fun x => p (f x)) := rfl

theorem chance_bind (Q : α → Trial β) (p : β → Prop) :
    (P.bind Q).chance p = P.E (fun x => (Q x).chance p) := P.bind_E Q _

/-- Multiply a uniform conditional lower bound by the probability
of the good outer event. -/
theorem chance_cond {Q : α → Trial β} {r : β → Prop} (hp : c ≤ P.chance p) (hd : 0 ≤ d)
    (cond : P.All fun x => p x → d ≤ (Q x).chance r) :
    c*d ≤ (P.bind Q).chance r := by
  refine (mul_le_mul_of_nonneg_right hp hd).trans ?_
  rw [chance_bind, mul_comm, chance, ← P.smul]
  apply P.mono
  intro i
  split
  · rename_i h
    rw [mul_one]
    exact cond i h
  · rw [mul_zero]
    exact chance_nonneg _ _

/-- Lower bound on one coefficient after fixing all other coefficients. -/
theorem chance_refresh {I : Type} [Fintype I] (Q : I → Trial α)
    (i : I) (r : (I → α) → Prop)
    (cond : (independent Q).All fun w =>
      c ≤ (Q i).chance (fun u => r (Function.update w i u))) :
    c ≤ (independent Q).chance r := by
  rw [chance, refresh Q i]
  exact (independent Q).le cond

#print axioms chance_nonneg
#print axioms chance_mono
#print axioms chance_one
#print axioms chance_both
#print axioms chance_map
#print axioms chance_bind
#print axioms chance_cond
#print axioms chance_refresh

end Trial

variable {X : Type*} {D : X → X → ℝ} {B : Set X} {g : X → ℝ}
  {L : Law X} {r v s : ℝ} {f : X → ℝ} {x y : X}

/-- A fresh launch perturbation, even when the root station is empty. -/
structure Free (D : X → X → ℝ) (B : Set X) (g : X → ℝ) : Prop where
  zero : ∀ x ∈ B, g x = 0
  base : ∃ x, g x = 0
  nonneg : ∀ x, 0 ≤ g x
  lip : ∀ x y, |g x - g y| ≤ 3 * D x y

theorem Free.bound (hg : Free D B g) (diam : ∀ x y, D x y ≤ r) (x : X) : g x ≤ 3*r := by
  obtain ⟨y,hy⟩ := hg.base
  have h := hg.lip x y
  rw [hy, sub_zero, abs_of_nonneg (hg.nonneg _)] at h
  linarith only [h, diam x y]

/-- Adding the sweep cutoff translates the event to a target mass. -/
theorem Clear.target (h : Clear f B v s) (sw : L.Sweep r f) (room : |v| + s ≤ r) :
    Target L B (r + v) s := by
  refine ⟨by linarith only [room, neg_le_abs v], ?_, ?_⟩
  · rw [sw.mass]
    linarith only [room, le_abs_self v]
  · intro z hz
    rw [sw.oneMass, add_sub_add_left_eq_sub]
    exact h z hz

/-- A common-bag pair test uses the narrower threshold interval
obtained by including the other endpoint. -/
theorem Clears.gap (h : Clears f B (f y) (f x) s) (sw : L.Sweep r f)
    (room : |f x| + s ≤ r) : Gap L (insert y B) x s := by
  have both : Clear f (insert y B) (f x) s := by
    rintro z (rfl | hz)
    · exact h.1
    · exact h.2 z hz
  simpa only [sw.oneMass, sub_self, abs_zero, sub_zero] using
    (both.target sw room).gap x

#print axioms Free.bound
#print axioms Clear.target
#print axioms Clears.gap

end GNRS.Width
