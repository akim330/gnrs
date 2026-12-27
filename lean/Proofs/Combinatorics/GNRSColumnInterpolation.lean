import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.Linarith

/-!
# Portal interpolation on one band component

This implements the recursive step in the pinned `interpolation.tex`,
lines 105–221. A singleton portal can occupy both slots. Each node
contributes three pairs of perturbed cones. The formulas preserve
the parent near the portals and limit inheritance at distant nodes.
-/

noncomputable section
namespace GNRS.Column.Interpolation
variable {X : Type*} [PseudoMetricSpace X]

/-- The input has contraction slack ζ. The desired error is 8δ. -/
structure Data (X : Type*) [PseudoMetricSpace X] where
  p : X → ℝ
  δ : ℝ
  ζ : ℝ
  pos : 0 < δ
  slack : 0 < ζ
  small : ζ < 1
  lip : ∀ x y, |p x - p y| ≤ (1 - ζ) * dist x y

namespace Data
variable (A : Data X)

/-- Lower endpoint of each noise interval. -/
def q : ℝ := A.ζ * A.δ / 20

lemma qpos : 0 < A.q := div_pos (mul_pos A.slack A.pos) (by norm_num)

lemma tiny : 2 * A.q ≤ A.δ / 10 := by
  unfold q
  linarith only [mul_lt_mul_of_pos_right A.small A.pos]

/-- Portal locations and the three scalar noises per portal. -/
structure Node where
  k : Bool → X
  α : Bool → Fin 3 → ℝ
  range : ∀ i j, A.q ≤ α i j ∧ α i j ≤ 2 * A.q

end Data

/-- Unit Lipschitz bound in the intrinsic distance. -/
def Short (F : X → ℝ) := ∀ x y, |F x - F y| ≤ dist x y

namespace Data.Node
variable {A : Data X} (U : A.Node)

/-- Upper approximation by noisy positive distance cones. -/
def tentative (v : X) := min (A.p (U.k false) + dist (U.k false) v + U.α false 0)
    (A.p (U.k true) + dist (U.k true) v + U.α true 0)

/-- The two envelopes use old values at the portals. -/
def up (F : X → ℝ) (v : X) := min (F (U.k false) + dist (U.k false) v - U.α false 1)
    (F (U.k true) + dist (U.k true) v - U.α true 1)

def down (F : X → ℝ) (v : X) := max (F (U.k false) - dist (U.k false) v + U.α false 2)
    (F (U.k true) - dist (U.k true) v + U.α true 2)

/-- Clamp the tentative value between two bounds containing the parent F. -/
def next (F : X → ℝ) (v : X) :=
  min (max (F v) (U.up F v)) (max (min (F v) (U.down F v)) (U.tentative v))

private lemma cone (k x y : X) (a b : ℝ) :
    |a + dist k x + b - (a + dist k y + b)| ≤ dist x y ∧
    |a + dist k x - b - (a + dist k y - b)| ≤ dist x y ∧
    |a - dist k x + b - (a - dist k y + b)| ≤ dist x y := by
  have h := dist_triangle k y x
  rw [dist_comm y x] at h
  simp only [abs_le]
  exact ⟨⟨by linarith [dist_triangle k x y], by linarith [dist_triangle k x y]⟩,
    ⟨by linarith [dist_triangle k x y], by linarith [dist_triangle k x y]⟩,
    ⟨by linarith [dist_triangle k x y], by linarith [dist_triangle k x y]⟩⟩

theorem short_tentative : Short U.tentative := by
  intro x y
  exact (abs_min_sub_min_le_max ..).trans (max_le (cone _ _ _ _ _).1 (cone _ _ _ _ _).1)

theorem short_next {F : X → ℝ} (h : Short F) : Short (U.next F) := by
  intro x y
  have hu : |U.up F x - U.up F y| ≤ dist x y :=
    (abs_min_sub_min_le_max ..).trans (max_le (cone _ _ _ _ _).2.1 (cone _ _ _ _ _).2.1)
  have hd : |U.down F x - U.down F y| ≤ dist x y :=
    (abs_max_sub_max_le_max ..).trans (max_le (cone _ _ _ _ _).2.2 (cone _ _ _ _ _).2.2)
  exact (abs_min_sub_min_le_max ..).trans (max_le
    ((abs_max_sub_max_le_max ..).trans (max_le (h x y) hu))
    ((abs_max_sub_max_le_max ..).trans (max_le
      ((abs_min_sub_min_le_max ..).trans (max_le (h x y) hd)) (U.short_tentative x y))))

/-- In the collar the interval collapses to the parent, even in the
presence of a second, distant portal. -/
theorem collar {F : X → ℝ} (h : Short F) (i : Bool) (v : X)
    (close : dist (U.k i) v ≤ A.ζ * A.δ / 50) :
    U.up F v < F v ∧ F v < U.down F v ∧ U.next F v = F v := by
  have near : 2 * dist (U.k i) v < A.q := by
    have := A.qpos
    unfold Data.q at *
    linarith
  obtain ⟨l, r⟩ := abs_le.mp (h (U.k i) v)
  have lo : U.up F v < F v := by
    have h := (U.range i 1).1
    unfold up
    cases i
    · exact (min_le_left _ _).trans_lt (by linarith)
    · exact (min_le_right _ _).trans_lt (by linarith)
  have hi : F v < U.down F v := by
    have h := (U.range i 2).1
    unfold down
    cases i
    · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
    · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  exact ⟨lo, hi, by rw [next, max_eq_left lo.le, min_eq_left hi.le,
    min_eq_left (le_max_left _ _)]⟩

/-- Layer points and child portals satisfy this distance test. -/
def Near (v : X) : Prop := ∃ i, dist (U.k i) v ≤ 11 * A.δ / 10

lemma tentative_bounds {v : X} (near : U.Near v) :
    A.p v ≤ U.tentative v ∧ U.tentative v ≤ A.p v + 3 * A.δ := by
  have lo (i : Bool) : A.p v ≤ A.p (U.k i) + dist (U.k i) v + U.α i 0 := by
    linarith only [(abs_le.mp (A.lip (U.k i) v)).1, (U.range i 0).1, A.qpos,
      mul_nonneg A.slack.le (dist_nonneg (x := U.k i) (y := v))]
  obtain ⟨i, hi⟩ := near
  have cap : A.p (U.k i) + dist (U.k i) v + U.α i 0 ≤ A.p v + 3 * A.δ := by
    linarith only [(abs_le.mp (A.lip (U.k i) v)).2, (U.range i 0).2, A.tiny, hi, A.pos,
      mul_nonneg A.slack.le (dist_nonneg (x := U.k i) (y := v))]
  refine ⟨le_min (lo false) (lo true), ?_⟩
  cases i
  · exact (min_le_left _ _).trans cap
  · exact (min_le_right _ _).trans cap

/-- It suffices to control the parent at the two new portals. -/
def Accurate (F : X → ℝ) := ∀ i, |F (U.k i) - A.p (U.k i)| ≤ 5 * A.δ

/-- A lower bound z for the distance times the contraction slack
improves both sides of the clamp. -/
lemma envelopes {F : X → ℝ} (old : U.Accurate F) {v : X} {z : ℝ}
    (far : ∀ i, z ≤ A.ζ * dist (U.k i) v) :
    A.p v - 5 * A.δ + z - 2 * A.q ≤ U.up F v ∧
    U.down F v ≤ A.p v + 5 * A.δ - z + 2 * A.q := by
  have upper (i : Bool) :
      A.p v - 5 * A.δ + z - 2 * A.q ≤ F (U.k i) + dist (U.k i) v - U.α i 1 := by
    linarith only [(abs_le.mp (old i)).1, (abs_le.mp (A.lip (U.k i) v)).1, far i, (U.range i 1).2]
  have lower (i : Bool) :
      F (U.k i) - dist (U.k i) v + U.α i 2 ≤ A.p v + 5 * A.δ - z + 2 * A.q := by
    linarith only [(abs_le.mp (old i)).2, (abs_le.mp (A.lip (U.k i) v)).2, far i, (U.range i 2).2]
  exact ⟨le_min (upper _) (upper _), max_le (lower _) (lower _)⟩

/-- Common error calculation for a layer point and a child portal.
The inherited branch need not be accurate at the evaluation point. -/
lemma error {F : X → ℝ} (old : U.Accurate F) {v : X} (near : U.Near v)
    {z e : ℝ} (far : ∀ i, z ≤ A.ζ * dist (U.k i) v)
    (noise : 5 * A.δ - z + 2 * A.q ≤ e) (size : 3 * A.δ ≤ e) :
    |U.next F v - A.p v| ≤ e := by
  obtain ⟨up, down⟩ := U.envelopes old far
  obtain ⟨lo, hi⟩ := U.tentative_bounds near
  refine abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr ?_, sub_le_comm.mp ?_⟩
  all_goals unfold next
  · exact min_le_of_right_le (max_le (min_le_of_right_le (by linarith)) (by linarith))
  · exact le_min (le_max_of_le_right (by linarith))
      (le_max_of_le_right (by linarith [A.pos]))

/-- Error at an arbitrary point of this layer. -/
theorem layer {F : X → ℝ} (old : U.Accurate F) {v : X} (near : U.Near v) :
    |U.next F v - A.p v| ≤ 6 * A.δ :=
  U.error old near (z := 0) (fun _ => mul_nonneg A.slack.le dist_nonneg)
    (by linarith [A.tiny, A.pos]) (by linarith [A.pos])

/-- At child portals the contraction slack pays for a new pair of
noises, so the error passed to the next level does not increase. -/
theorem child {F : X → ℝ} (old : U.Accurate F) {v : X} (near : U.Near v)
    (away : ∀ i, A.δ / 10 ≤ dist (U.k i) v) :
    |U.next F v - A.p v| ≤ 5 * A.δ := by
  refine U.error old near (z := 2 * A.q) ?_ (by linarith) (by linarith [A.pos])
  intro i
  unfold Data.q
  linarith only [mul_le_mul_of_nonneg_left (away i) A.slack.le]

/-- A distant node cannot select a parent value still accurate at v.
This uses the lower bound on the tentative formula in addition to
the lower bound on the upper envelope. -/
theorem obstruction {F : X → ℝ} (old : U.Accurate F) {v : X}
    (far : ∀ i, 13 * A.δ ≤ A.ζ * dist (U.k i) v) :
    A.p v + 7 * A.δ < U.next F v := by
  have coneBound (i : Bool) :
      A.p v + 7 * A.δ < A.p (U.k i) + dist (U.k i) v + U.α i 0 := by
    linarith only [(abs_le.mp (A.lip (U.k i) v)).1, far i, A.pos, A.qpos, (U.range i 0).1]
  exact lt_min (lt_max_of_lt_right (by linarith only [(U.envelopes old far).1, A.tiny, A.pos]))
    (lt_max_of_lt_right (lt_min (coneBound _) (coneBound _)))

#print axioms Data.qpos
#print axioms Data.tiny
#print axioms cone
#print axioms short_tentative
#print axioms short_next
#print axioms collar
#print axioms tentative_bounds
#print axioms envelopes
#print axioms error
#print axioms layer
#print axioms child
#print axioms obstruction
end Data.Node
end GNRS.Column.Interpolation
