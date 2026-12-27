import Proofs.Combinatorics.GNRSWidthPair

/-!
# Finite conditional estimates for a frozen slot

The only conditional information needed is orthogonality of the
centered column integral to every function of the other slots. It
suffices to test against the sign of the conditional gap. This
avoids regular conditional probabilities and keeps the statement
valid when different descendant assignments have different sample
spaces.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset

variable {V : Type*} {I : Type} {i j : I} {s : Finset I} {X Y : Set V}
  {P : Trial (I → Law V)} {A B C : I → Law V} {m g : ℝ} {x y : V}

/-- The value of a test is independent of changing slot `i` alone. -/
def Ignores {α : Type*} (i : I) (F : (I → Law V) → α) : Prop :=
  ∀ B C, (∀ j, j ≠ i → B j = C j) → F B = F C

/-- The expected integral in a frozen column conditional on all
the other slots is the fixed value `m`. -/
def Centered (P : Trial (I → Law V)) (i : I) (x : V) (m : ℝ) : Prop :=
  ∀ F : (I → Law V) → ℝ, Ignores i F →
    P.E (fun B => F B * ((B i).oneMass x - m)) = 0

theorem Centered.of_fixed (h : P.All fun B => (B i).oneMass x = m) :
    Centered P i x m := by
  intro F _
  apply Trial.eq
  intro j
  rw [h j, sub_self, mul_zero]

/-- Conditional Jensen, using just the signed linear test. -/
theorem Centered.abs (h : Centered P i x m) {F : (I → Law V) → ℝ} (free : Ignores i F) :
    P.E (fun B => |F B + m|) ≤ P.E (fun B => |F B + (B i).oneMass x|) := by
  let sign := fun B => if 0 ≤ F B + m then (-1 : ℝ) else 1
  have skip : Ignores i sign := by
    intro B C same
    unfold sign
    rw [free B C same]
  have bound (B : I → Law V) :
      |F B + m| ≤ |F B + (B i).oneMass x| + sign B * ((B i).oneMass x - m) := by
    unfold sign
    split
    · rename_i nonneg
      rw [abs_of_nonneg nonneg]
      linarith only [le_abs_self (F B + (B i).oneMass x)]
    · rename_i neg
      rw [abs_of_neg (lt_of_not_ge neg)]
      linarith only [neg_le_abs (F B + (B i).oneMass x)]
  have b := P.mono (f := fun B => |F B + m|) (g := fun B =>
      |F B + (B i).oneMass x| + sign B * ((B i).oneMass x - m)) (fun _ => bound _)
  rw [Trial.plus, h sign skip, add_zero] at b
  exact b

/-- The conditional estimate loses only a factor of two, uniformly
in any offset determined by the other slots. -/
theorem Centered.gain (h : Centered P i x m)
    (gap : P.All fun B => g ≤ |(B i).oneMass x - m|)
    {F : (I → Law V) → ℝ} (free : Ignores i F) :
    g / 2 ≤ P.E (fun B => |F B + (B i).oneMass x|) := by
  have b : g ≤ P.E (fun B => |F B + (B i).oneMass x| + |F B + m|) := by
    apply Trial.le
    intro j
    apply (gap j).trans
    rw [← add_sub_add_left_eq_sub ((P.val j i).oneMass x) m (F (P.val j))]
    exact abs_sub _ _
  rw [Trial.plus] at b
  linarith only [b, h.abs free]

variable [Fintype I]

/-- The unnormalized total column mass. -/
def total (B : I → Law V) (x : V) : ℝ := ∑ i, (B i).oneMass x

/-- A one-column estimate which can later be compared with any
independently drawn column on the other side of the station. -/
def Spread (P : Trial (I → Law V)) (x : V) (g : ℝ) : Prop :=
  ∀ t : ℝ, g ≤ P.E (fun B => |t + total B x|)

/-- Two-column estimate before averaging over the slots. -/
def Separate (P : Trial (I → Law V)) (x y : V) (g : ℝ) : Prop :=
  ∀ t : ℝ, g ≤ P.E (fun B => |t + (total B x - total B y)|)

/-- One frozen column with a forced endpoint gap. -/
theorem Centered.spread (h : Centered P i x m)
    (gap : P.All fun B => g ≤ |(B i).oneMass x - m|) : Spread P x (g / 2) := by
  intro t
  let rest := fun B : I → Law V => t + ∑ j ∈ univ.erase i, (B j).oneMass x
  have free : Ignores i rest := by
    intro B C same
    exact congrArg (t + ·) (sum_congr rfl fun j hj => by rw [same j (mem_erase.mp hj).1])
  apply (h.gain gap free).trans_eq
  apply Trial.congr
  intro j
  unfold rest total
  rw [add_assoc, sum_erase_add _ _ (mem_univ i)]

#print axioms Centered.of_fixed
#print axioms Centered.abs
#print axioms Centered.gain
#print axioms Spread
#print axioms Separate
#print axioms Centered.spread

end GNRS.Width
