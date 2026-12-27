import Proofs.Combinatorics.GNRSColumnInterpolation

/-!
# Names along a chain of interpolation nodes

This is the deterministic ancestor argument in the pinned
`interpolation.tex`. Only the prefix up to depth n is used. We
retain the old name whenever its value is unchanged, including ties.
The obstruction at depth n − M bounds the number of possible names
even for a very long chain.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Interpolation
variable {X : Type*} [PseudoMetricSpace X] {A : Data X}

/-- Depth, portal slot and kind of cone. -/
abbrev Name := ℕ × Bool × Fin 3

/-- At depth zero only the tentative formula is used. -/
def value (U : ℕ → A.Node) : ℕ → X → ℝ
  | 0 => (U 0).tentative
  | n+1 => (U (n+1)).next (value U n)

theorem short (U : ℕ → A.Node) (n : ℕ) : Short (value U n) := by
  induction n with
  | zero => exact (U 0).short_tentative
  | succ n ih => exact (U (n+1)).short_next ih

/-- Intercepts do not include the noise of the atom itself.
Only strictly earlier nodes may affect this function. -/
def base (U : ℕ → A.Node) (d : Name) (v : X) : ℝ :=
  let k := (U d.1).k d.2.1
  let old := if d.1 = 0 then 0 else value U (d.1-1) k
  if d.2.2 = 0 then A.p k + dist k v
  else if d.2.2 = 1 then old + dist k v else old - dist k v

/-- The upper envelope uses a negative perturbation. -/
def atom (U : ℕ → A.Node) (d : Name) (v : X) : ℝ :=
  if d.2.2 = 1 then base U d v - (U d.1).α d.2.1 d.2.2
  else base U d v + (U d.1).α d.2.1 d.2.2

variable (U : ℕ → A.Node)

lemma atom_short (d : Name) : Short (atom U d) := by
  intro x y
  have t := dist_triangle ((U d.1).k d.2.1) y x
  rw [dist_comm y x] at t
  have s := dist_triangle ((U d.1).k d.2.1) x y
  unfold atom base
  dsimp only
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith only [t, s]

/-- A new value must come from one of six actual cones. -/
lemma new_value (n : ℕ) (v : X) (changed : n ≠ 0 → value U n v ≠ value U (n-1) v) :
    ∃ i : Bool × Fin 3, value U n v = atom U (n, i) v := by
  have tent : ∃ i : Bool × Fin 3, (U n).tentative v = atom U (n,i) v := by
    unfold Data.Node.tentative
    rcases min_choice (A.p ((U n).k false) + dist ((U n).k false) v + (U n).α false 0)
      (A.p ((U n).k true) + dist ((U n).k true) v + (U n).α true 0) with h | h
    · exact ⟨(false, 0), h⟩
    · exact ⟨(true, 0), h⟩
  cases n with
  | zero => exact tent
  | succ n =>
    let F := value U n
    let W := U (n+1)
    have unequal : W.next F v ≠ F v := changed (Nat.succ_ne_zero n)
    change ∃ i, W.next F v = atom U (n+1,i) v
    unfold Data.Node.next
    rcases min_choice (max (F v) (W.up F v))
      (max (min (F v) (W.down F v)) (W.tentative v)) with hu | hl
    · rw [hu]
      rcases max_choice (F v) (W.up F v) with h | h
      · exact (unequal (hu.trans h)).elim
      rw [h]
      unfold Data.Node.up
      rcases min_choice (F (W.k false) + dist (W.k false) v - W.α false 1)
        (F (W.k true) + dist (W.k true) v - W.α true 1) with e | e
      · exact ⟨(false, 1), e⟩
      · exact ⟨(true, 1), e⟩
    · rw [hl]
      rcases max_choice (min (F v) (W.down F v)) (W.tentative v) with h | h
      · rw [h]
        rcases min_choice (F v) (W.down F v) with e | e
        · exact (unequal (hl.trans (h.trans e))).elim
        rw [e]
        unfold Data.Node.down
        rcases max_choice (F (W.k false) - dist (W.k false) v + W.α false 2)
          (F (W.k true) - dist (W.k true) v + W.α true 2) with a | a
        · exact ⟨(false, 2), a⟩
        · exact ⟨(true, 2), a⟩
      · rw [h]
        exact tent

/-- Select a name by inheritance, with a fixed choice for ties
among new cones. Unused root slots never have to be selected. -/
def pick : ℕ → X → Name
  | 0, v => (0, (new_value U 0 v (fun ne => (ne rfl).elim)).choose)
  | n+1, v =>
    if h : value U (n+1) v = value U n v then pick n v
    else (n+1, (new_value U (n+1) v (fun _ => h)).choose)

/-- Persistence of an inherited name entails the same value through
every intervening formula, and the indicated atom evaluates to it. -/
theorem picked (n : ℕ) (v : X) :
    (pick U n v).1 ≤ n ∧ value U n v = atom U (pick U n v) v ∧
    ∀ j, (pick U n v).1 ≤ j → j ≤ n → value U j v = value U n v := by
  induction n with
  | zero =>
    rw [pick]
    exact ⟨le_rfl, (new_value U 0 v (fun ne => (ne rfl).elim)).choose_spec, fun j _ hj => by
      rw [Nat.eq_zero_of_le_zero hj]⟩
  | succ n ih =>
    rw [pick]
    split
    · rename_i h
      refine ⟨ih.1.trans (Nat.le_succ _), h.trans ih.2.1, fun j lo hi => ?_⟩
      by_cases last : j = n + 1
      · rw [last]
      exact (ih.2.2 j lo (by omega)).trans h.symm
    · rename_i h
      exact ⟨le_rfl, (new_value U (n+1) v (fun _ => h)).choose_spec,
        fun j lo hi => by rw [le_antisymm hi lo]⟩


/-- Switches at consecutive depths preserve the actual selected name. -/
theorem collar_name (n : ℕ) (v : X) (i : Bool)
    (close : dist ((U (n+1)).k i) v ≤ A.ζ * A.δ / 50) :
    value U (n+1) v = value U n v ∧ pick U (n+1) v = pick U n v := by
  have same : value U (n+1) v = value U n v :=
    ((U (n+1)).collar (short U n) i v close).2.2
  exact ⟨same, by rw [pick, dite_eq_left same]⟩

/-- Interportal estimates along the prefix, with no constraint on
the unused tail. -/
structure Spaced (n : ℕ) : Prop where
  near : ∀ j < n, ∀ i, (U j).Near ((U (j+1)).k i)
  away : ∀ j < n, ∀ i k, A.δ / 10 ≤ dist ((U j).k k) ((U (j+1)).k i)

variable {U} {n M : ℕ}

theorem Spaced.accurate (S : Spaced U n) (j : ℕ) (hj : j < n) :
    (U (j+1)).Accurate (value U j) := by
  induction j with
  | zero =>
    intro i
    obtain ⟨lo, hi⟩ := (U 0).tentative_bounds (S.near 0 hj i)
    rw [value, abs_le]
    constructor <;> linarith [A.pos]
  | succ j ih =>
    intro i
    exact (U (j+1)).child (ih (by omega)) (S.near _ hj i) (S.away _ hj i)

/-- Error on the actual layer of a chain, including at the root. -/
theorem Spaced.layer (S : Spaced U n) (v : X) (near : (U n).Near v) :
    |value U n v - A.p v| ≤ 6 * A.δ := by
  cases n with
  | zero =>
    obtain ⟨lo, hi⟩ := (U 0).tentative_bounds near
    rw [value, abs_le]
    constructor <;> linarith [A.pos]
  | succ j => exact (U (j+1)).layer (S.accurate j (by omega)) near

/-- The depth bound uses only final accuracy. The point can have
entered this formula through a collar from the next layer. -/
theorem Spaced.recent (S : Spaced U n) (v : X)
    (accuracy : |value U n v - A.p v| ≤ 6 * A.δ)
    (far : M < n → ∀ i, 13 * A.δ ≤ A.ζ * dist ((U (n-M)).k i) v) :
    n-M ≤ (pick U n v).1 := by
  by_contra! early
  have lt : M < n := by omega
  obtain ⟨j, eq⟩ : ∃ j, n-M = j+1 := ⟨n-M-1, by omega⟩
  have f := far lt
  rw [eq] at f
  have high : A.p v + 7 * A.δ < value U (j+1) v :=
    (U (j+1)).obstruction (S.accurate j (by omega)) f
  rw [(picked U n v).2.2 _ (by omega) (by omega)] at high
  linarith only [high, (abs_le.mp accuracy).2, A.pos]

/-- Radial comparison gives the distance test at the relevant
ancestor. Here 3a ≤ δ and ζ(M−1) ≥ 13 suffice. -/
theorem far_of_radial {o v k : X} {a : ℝ} (width : 3*a ≤ A.δ)
    (depth : 13 ≤ A.ζ * ((M : ℝ)-1)) (hm : M < n)
    (point : (n : ℝ)*A.δ-a ≤ dist o v)
    (portal : dist o k ≤ ((n-M : ℕ) : ℝ)*A.δ+2*a) :
    13 * A.δ ≤ A.ζ * dist k v := by
  rw [Nat.cast_sub hm.le] at portal
  have bound : ((M : ℝ)-1)*A.δ ≤ dist k v := by
    linarith only [dist_triangle o k v, width, point, portal]
  exact (mul_le_mul_of_nonneg_right depth A.pos.le).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left bound A.slack.le)

#print axioms short
#print axioms atom_short
#print axioms new_value
#print axioms picked
#print axioms collar_name
#print axioms Spaced.accurate
#print axioms Spaced.layer
#print axioms Spaced.recent
#print axioms far_of_radial
end GNRS.Column.Interpolation
