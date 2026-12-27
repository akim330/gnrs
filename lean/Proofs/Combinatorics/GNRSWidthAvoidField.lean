import Proofs.Combinatorics.GNRSWidthAvoidEvents

/-!
# Reading gap tests on a prepared field

In `sub:widthsep` and `sub:widthbag` of `Papers/gnrs-article.tex`,
the prepared levels are fixed before drawing fresh coefficients. A
three-Lipschitz noise field at amplitude `a` uses at most `3a` of
the available unit Lipschitz budget. We can freeze all other draws
and test a single coefficient even when it affects some untested
recorded points.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Avoid

variable {X : Type*} {D : X → X → ℝ} {H R h0 g : X → ℝ} {A B C T : Set X}
  {π : X → X} {k m n : ℕ} {M b c Q ε l a : ℝ} {x y : X}

/-- Before the last fresh block, enough room remains for a perturbation
of Lipschitz constant at most `3a`. -/
def Prepared (D : X → X → ℝ) (H h0 : X → ℝ) (a : ℝ) : Prop :=
  ∀ x y, |(h0 x - H x) - (h0 y - H y)| ≤ (1-3*a) * D x y

/-- The level in the new plus slot. -/
def shifted (h0 : X → ℝ) (a : ℝ) (g : X → ℝ) (x : X) := h0 x + a*g x

/-- Avoid all recorded levels at the test station. -/
def Pass (h0 : X → ℝ) (a : ℝ) (B : Set X) (x : X) (s : ℝ) (g : X → ℝ) : Prop :=
  Clear (shifted h0 a g) B (shifted h0 a g x) s

/-- Also avoid the chosen second endpoint's displayed level. -/
def PairTest (h0 : X → ℝ) (a : ℝ) (B : Set X) (x y : X) (s : ℝ) (g : X → ℝ) : Prop :=
  Clears (shifted h0 a g) B (shifted h0 a g y) (shifted h0 a g x) s

theorem Prepared.field (base : Prepared D H h0 a) (ha : 0 < a)
    (free : Free D B g) (x y : X) :
    |(shifted h0 a g x - H x) - (shifted h0 a g y - H y)| ≤ 1 * D x y := by
  rw [show shifted h0 a g x - H x - (shifted h0 a g y - H y) =
    (h0 x - H x - (h0 y - H y)) + a*(g x-g y) by unfold shifted; ring]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_of_pos ha]
  linarith only [base x y, mul_le_mul_of_nonneg_left (free.lip x y) ha.le]

/-- On two true points the total displayed level is two-Lipschitz. -/
theorem Prepared.true_lip (base : Prepared D H h0 a) (ha : 0 < a)
    (free : Free D B g) (true_lip : |H x - H y| ≤ D x y) :
    |shifted h0 a g x - shifted h0 a g y| ≤ 2 * D x y := by
  have h := base.field ha free x y
  rw [sub_sub_sub_comm] at h
  have t := abs_sub_le (shifted h0 a g x - shifted h0 a g y) (H x - H y) 0
  rw [sub_zero, sub_zero] at t
  linarith only [true_lip,h,t]

variable [Finite X] (P : Parameters k m c Q ε) (S : Station D H R A B π k m M b)
  {f : ℝ → X → ℝ} {v : ℝ}
include S

/-- Fix all other coefficients. The amplitude before multiplying by
`a` is `v`. Recorded points outside `T` may move with the coefficient. -/
theorem Avoid.Parameters.frozen (hn : P.n₀ ≤ n) (hl : 0 < l) (hM : 0 < M)
    (ha : 0 < a) (base : Prepared D H h0 a) (free : Free D C (f 0))
    (sub : T ⊆ B) (fixed : ∀ u, ∀ y ∈ T, f u y = f 0 y)
    (vary : ∀ u t, f u x - f t x = v * (u-t))
    (low : c*l ≤ a*v) (high : a*v ≤ Q*l) (extra : ℝ) :
    1 - ε ≤ (grid n).chance (fun u => Clears (shifted h0 a (f u)) T extra
      (shifted h0 a (f u) x) (P.δ*l)) := by
  let value (u : ℝ) := shifted h0 a (f u) x
  have step (u t : ℝ) : value u - value t = a*v*(u-t) := by
    unfold value shifted
    rw [add_sub_add_left_eq_sub, ← mul_sub, vary]
    ring
  have expand : Stretch c l value :=
    affine (low.trans (le_abs_self _)) (fun u _ t _ => step u t)
  have diam : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, |value u - value t| ≤ Q*l := by
    rintro u ⟨u0,u1⟩ t ⟨t0,t1⟩
    have pos := (mul_pos P.hc hl).le.trans low
    rw [step, abs_mul, abs_of_nonneg pos]
    exact (mul_le_of_le_one_right pos (abs_le.mpr ⟨by linarith, by linarith⟩)).trans high
  have ok := P.station S hn hl hM zero_le_one le_rfl
    (fun p _ q _ => base.field ha free p q) expand diam extra
  refine ok.trans ((grid n).chance_mono (p := fun u =>
    Clears (shifted h0 a (f 0)) B extra (value u) (P.δ*l)) ?_)
  intro i h
  refine ⟨h.1, ?_⟩
  intro z hz
  have eq : shifted h0 a (f ((grid n).val i)) z = shifted h0 a (f 0) z :=
    by rw [shifted, shifted, fixed _ z hz]
  rw [eq]
  exact h.2 z (sub hz)

/-- The fixed test, including one other endpoint. -/
theorem Avoid.Parameters.pair (hn : P.n₀ ≤ n) (hl : 0 < l) (hM : 0 < M)
    (ha : 0 < a) (base : Prepared D H h0 a) (free : Free D B (f 0))
    (fixed : ∀ u, ∀ z ∈ B, f u z = f 0 z) (other : ∀ u, f u y = f 0 y)
    (vary : ∀ u t, f u x - f t x = v * (u-t))
    (low : c*l ≤ a*v) (high : a*v ≤ Q*l) :
    1 - ε ≤ (grid n).chance (fun u => PairTest h0 a B x y (P.δ*l) (f u)) := by
  refine (P.frozen S hn hl hM ha base free (Set.Subset.refl _) fixed vary low high
    (shifted h0 a (f 0) y)).trans ((grid n).chance_mono ?_)
  intro i h
  have eq : shifted h0 a (f ((grid n).val i)) y = shifted h0 a (f 0) y :=
    by rw [shifted, shifted, other]
  unfold PairTest
  rw [eq]
  exact h

/-- The fixed test on an arbitrary subset. The requested margin may
be smaller than the margin actually obtained. -/
theorem Avoid.Parameters.pass (hn : P.n₀ ≤ n) (hl : 0 < l) (hM : 0 < M)
    (ha : 0 < a) (base : Prepared D H h0 a) (free : Free D C (f 0))
    (sub : T ⊆ B) (fixed : ∀ u, ∀ y ∈ T, f u y = f 0 y)
    (vary : ∀ u t, f u x - f t x = v * (u-t))
    (low : c*l ≤ a*v) (high : a*v ≤ Q*l) {s : ℝ} (small : s ≤ P.δ*l) :
    1 - ε ≤ (grid n).chance (fun u => Pass h0 a T x s (f u)) := by
  refine (P.frozen S hn hl hM ha base free sub fixed vary low high 0).trans
    ((grid n).chance_mono ?_)
  intro i h z hz
  exact small.trans (h.2 z hz)

#print axioms Prepared.field
#print axioms Prepared.true_lip
#print axioms Avoid.Parameters.frozen
#print axioms Avoid.Parameters.pair
#print axioms Avoid.Parameters.pass

end GNRS.Width
