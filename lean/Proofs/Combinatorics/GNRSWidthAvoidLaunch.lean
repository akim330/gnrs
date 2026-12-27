import Proofs.Combinatorics.GNRSWidthAvoidBumps

/-!
# Separator launch and far tests

The coefficient of launch distance separates a true point from the
launch station. A padded bump separates that same point from any
subset of a later station outside its support. In either case, fix the
other coefficients only for the duration of the test.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width.Avoid
open Assembly Finset

variable {X : Type*} [PseudoMetricSpace X] [Fintype X]

/-- The launch distance function and its basic metric properties. -/
structure Launch (B : Set X) (r : X → ℝ) : Prop where
  ne : B.Nonempty
  zero : ∀ x ∈ B, r x = 0
  nn : ∀ x, 0 ≤ r x
  lip : ∀ x y, |r x - r y| ≤ dist x y

/-- Coefficients are sampled independently after choosing the partitions. -/
def samples (n : ℕ) (J : Finset ℤ) (r : X → ℝ) (label : ℤ → X → X) (τ : ℝ) :=
  (cube (Schedule.Index X J) n).map (scalar r label τ)

namespace Launch
variable {J : Finset ℤ} {r R H h0 : X → ℝ} {x : X} {A B C T : Set X}
  {π : X → X} {label : ℤ → X → X} {n k m : ℕ} {M b a c ε s τ : ℝ}
  (L : Launch B r)

include L

theorem valid (J : Finset ℤ) (n : ℕ) (label : ℤ → X → X) (hτ : 0 ≤ τ) :
    (samples n J r label τ).All (Free dist B) :=
  fun j => scalar_free L.ne L.zero L.nn L.lip _ hτ (cube_unit _ _ j)

/-- A fixed-target test at launch-distance scale. All slopes on the
desired subset vanish in the distinguished coordinate. -/
theorem fixed (cfg : Parameters k m c 1 ε) (S : Station dist H R A C π k m M b)
    (hn : cfg.n₀ ≤ n) (hM : 0 < M) (ha : 0 < a) (small : a ≤ 1)
    (hτ : 0 ≤ τ) (base : Prepared dist H h0 a) (pos : 0 < r x) (sub : T ⊆ C)
    (i : Schedule.Index X J) (low : c*r x ≤ a*Schedule.slope r label τ x i)
    (high : Schedule.slope r label τ x i ≤ r x)
    (off : ∀ y ∈ T, Schedule.slope r label τ y i = 0) (le : s ≤ cfg.δ * r x) :
    1-ε ≤ (samples n J r label τ).chance (Pass h0 a T x s) := by
  rw [samples,Trial.chance_map]
  apply cube_lower i
  intro w unit
  let f (u : ℝ) := scalar r label τ (Function.update w i u)
  apply cfg.pass S hn pos hM ha base (scalar_free L.ne L.zero L.nn L.lip _ hτ
    (update_zero unit i)) sub _ (scalar_step r label τ w i x) low _ le (f := f)
  · intro u y hy
    apply sub_eq_zero.mp
    unfold f
    rw [scalar_step,off _ hy,zero_mul]
  · rw [one_mul]
    exact (mul_le_mul_of_nonneg_left high ha.le).trans (mul_le_of_le_one_left pos.le small)

/-- The launch estimate does not require padding. It is uniform in
the bump width and the partitions. -/
theorem own (cfg : Parameters k m a 1 ε) (S : Station dist H R A B π k m M b)
    (hn : cfg.n₀ ≤ n) (hM : 0 < M) (ha : 0 < a) (small : a ≤ 1)
    (hτ : 0 ≤ τ) (base : Prepared dist H h0 a) (pos : 0 < r x) :
    1-ε ≤ (samples n J r label τ).chance (Pass h0 a B x (cfg.δ * r x)) := by
  apply L.fixed cfg S hn hM ha small hτ base pos (Set.Subset.refl _)
    none le_rfl le_rfl _ le_rfl
  intro z hz
  exact L.zero _ hz

/-- At the scale just below launch distance the distinguished padded
part gives a gap even at the full launch-distance scale. -/
theorem far {p : ℝ} (cfg : Parameters k m (a*p*τ/12) 1 ε)
    (S : Station dist H R A C π k m M b)
    (hn : cfg.n₀ ≤ n) (hM : 0 < M) (ha : 0 < a) (small : a ≤ 1)
    (hτ : 0 < τ) (narrow : τ ≤ 1) (hp : 0 < p) (hp' : p ≤ 1/8)
    (base : Prepared dist H h0 a) (pos : 0 < r x)
    (sub : T ⊆ C) (outside : ∀ y ∈ T, τ*r x < dist x y)
    (z : J) (lo : 2^z.val ≤ r x) (hi : r x < 2*2^z.val)
    (parts : Parts dist (τ*2^z.val) (label z.val))
    (pad : Padded dist p (τ*2^z.val) x (label z.val)) (le : s ≤ cfg.δ * r x) :
    1-ε ≤ (samples n J r label τ).chance (Pass h0 a T x s) := by
  obtain ⟨i,low,high,off⟩ := coefficient hτ narrow hp hp' lo hi parts pad
  refine L.fixed cfg S hn hM ha small hτ.le base pos sub i ?_ high
    (fun z hz => off _ (outside z hz)) le
  linarith only [mul_le_mul_of_nonneg_left low ha.le]

#print axioms valid
#print axioms fixed
#print axioms own
#print axioms far

end Launch
end GNRS.Width.Avoid
