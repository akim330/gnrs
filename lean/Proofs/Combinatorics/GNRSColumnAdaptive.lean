import Proofs.Combinatorics.GNRSColumnHistory

/-!
# The adaptive scale law

Prepend the randomized step at scale n to the continuations already
constructed for each possible next state. At the new first step,
persistence and immediate payment are decided before the continuation.
At every other step they are linear inequalities on the continuation
law. Thus the procedure never conditions a choice on the designated
pair.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column
open SimpleGraph Problem Separation Finset

namespace Draw
variable {X Y : Type*} (A : Draw X)

/-- Remember the sampled row so that its proofs, as well as its
output, are available when choosing the continuation. -/
def indexed : Draw A.Ω := ⟨A.Ω,A.finite,A.w,A.pos,A.norm,id⟩

lemma prob_congr {E F : X → Prop} (h : ∀ x, E x ↔ F x) : A.prob E = A.prob F :=
  congrArg A.prob (funext fun x => propext (h x))

/-- A continuation never changes a decision already made at its root. -/
lemma prob_first (B : A.Ω → Draw Y) (E : Y → Prop) (C : X → Prop)
    (fixed : ∀ a j, E ((B a).out j) ↔ C (A.out a)) :
    (A.indexed.bind B).prob E = A.prob C := by
  rw [prob_bind]
  change (∑ a, A.w a * (B a).prob E) = ∑ a, if C (A.out a) then A.w a else 0
  refine sum_congr rfl fun a _ => ?_
  by_cases h : C (A.out a)
  · simp only [prob, mass, fixed, h, ↓reduceIte, Draw.norm, mul_one]
  · simp only [prob, mass, fixed, h, ↓reduceIte, sum_const_zero, mul_zero]

end Draw

namespace Root.Links
variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Links} {m n N : ℕ} {base : ℤ} {i : Fin m}
  {F : R.Duo} {p b C ρ η : ℝ}

namespace Story

/-- Joint estimates on a branch of the execution tree. The loss event
includes the old common chart, even for continuations starting after
a split. -/
structure Bounds (p b C ρ η : ℝ) (A : Draw (Story D base i n F)) : Prop where
  persistence : ∀ x t k, k < n → 0 < t → t / radius base i k ≤ ρ →
    A.prob (fun L => D.Together (L.state (k+1)) x t ∧ ¬ D.Together (L.state k) x t) ≤
      C * (t / radius base i k + η)
  success : ∀ x y j, j < n → radius base i j ≤ distance G l x y →
    distance G l x y < 2 * radius base i j →
    p * A.prob (fun L => D.Together (L.state (j+1)) x (20 * radius base i j)) ≤
      A.prob (fun L => D.Pays (radius base i j) b (L.state (j+1)) (L.field j) x y)

variable {valid : R.Duo → Prop} {A : Draw R.Change}
  (st : D.OneStep (radius base i n) p b C ρ η F valid A)
  (tail : ∀ a : A.Ω, Draw (Story D base i n (A.out a).next))

/-- Draw the first step, then the continuation attached to its row. -/
def extend (st : D.OneStep (radius base i n) p b C ρ η F valid A)
    (tail : ∀ a : A.Ω, Draw (Story D base i n (A.out a).next)) :
    Draw (Story D base i (n+1) F) :=
  A.indexed.bind fun a => (tail a).map (prepend (st.legal a))

/-- The input is fixed, and the first output is independent of the tail. -/
theorem first (E : R.Duo → R.Duo → R.Signal → Prop) :
    (extend st tail).prob (fun L => E (L.state (n+1)) (L.state n) (L.field n)) =
      A.prob (fun a => E F a.next a.P) := by
  refine A.prob_first _ _ _ fun a j => ?_
  let T := prepend (st.legal a) ((tail a).out j)
  change E (T.state (n+1)) (T.state n) (T.field n) ↔ _
  rw [T.source]
  have next : T.state n = (A.out a).next := by
    change (if n < n then _ else ((tail a).out j).state n) = _
    rw [ite_eq_right (lt_irrefl _), source]
  have signal : T.field n = (A.out a).P := ite_eq_left rfl
  rw [next,signal]

theorem bounds_extend (hC : 0 ≤ C) (hη : 0 ≤ η)
    (good : ∀ a, Bounds p b C ρ η (tail a)) :
    Bounds p b C ρ η (extend st tail) := by
  constructor
  · intro x t k hk ht rel
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl|lt
    · rw [first st tail (fun f g _ => D.Together f x t ∧ ¬ D.Together g x t)]
      by_cases old : D.Together F x t
      · exact (A.prob_mono (fun _ h => h.2)).trans (st.persistence x t ht rel old)
      · rw [A.prob_none (fun _ h => old h.1)]
        have pos := radius_pos base i k
        positivity
    · apply Draw.bind_upper
      intro a
      rw [Draw.prob_map]
      simp only [prepend, not_lt.mpr lt.le, not_lt.mpr (Nat.succ_le_of_lt lt), ↓reduceIte]
      exact (good a).persistence x t k lt ht rel
  · intro x y j hj lo hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · rw [first st tail (fun f _ _ => D.Together f x (20 * radius base i j)),
        first st tail (fun f _ P => D.Pays (radius base i j) b f P x y)]
      by_cases old : D.Together F x (20 * radius base i j)
      · rw [A.prob_all (fun _ => old),mul_one]
        exact st.success x y lo hi old
      · rw [A.prob_none (fun _ => old),mul_zero]
        exact A.prob_nonneg _
    · apply Draw.bind_compare
      intro a
      rw [Draw.prob_map,Draw.prob_map]
      simp only [prepend, not_lt.mpr (Nat.succ_le_of_lt lt), lt.ne, ↓reduceIte]
      exact (good a).success x y j lt lo hi

end Story

/-- One adaptive choice for every valid input, with all success tests
using the same distribution. The next (smaller) scale is specified
only to state the output invariant. -/
structure Policy (D : R.Links) (p b C ρ η : ℝ) where
  valid : ℝ → R.Duo → Prop
  start : ∀ r, 0 < r → valid r (fresh R)
  step : ∀ r s, 0 < r → 0 < s → 200000000000*s ≤ r → ∀ F, valid r F →
    ∃ A, D.OneStep r p b C ρ η F (valid s) A

namespace Policy

variable (P : D.Policy p b C ρ η) (gap : 200000000000 < (2 : ℝ)^m)
  (hC : 0 ≤ C) (hη : 0 ≤ η)

/-- The next scale of an n-step suffix. At the empty suffix the
choice is immaterial, but it still respects the spacing. -/
def initialScale (base : ℤ) (i : Fin m) : ℕ → ℝ
  | 0 => radius base i 0 / 200000000000
  | j+1 => radius base i j

lemma initial_pos (base : ℤ) (i : Fin m) (n : ℕ) : 0 < initialScale base i n := by
  cases n with
  | zero => exact div_pos (radius_pos ..) (by norm_num)
  | succ => exact radius_pos ..

include gap in
lemma spacing (base : ℤ) (i : Fin m) (n : ℕ) :
    200000000000 * initialScale base i n ≤ radius base i n := by
  cases n with
  | zero => rw [initialScale]; linarith
  | succ k =>
    rw [initialScale, radius_add, pow_one, mul_comm]
    exact mul_le_mul_of_nonneg_left gap.le (radius_pos ..).le

include gap hC hη in
/-- Backward induction constructs all finite continuation laws. In the
success estimate the old common-chart probability is kept on the left
throughout, including when it is zero. -/
theorem histories (base : ℤ) (i : Fin m) (n : ℕ) (F : R.Duo)
    (ok : P.valid (initialScale base i n) F) :
    ∃ A : Draw (Story D base i n F), Story.Bounds p b C ρ η A := by
  induction n generalizing F with
  | zero =>
    refine ⟨Draw.pure (Story.done D base i F),?_,?_⟩
    · intro _ _ k hk
      omega
    · intro _ _ j hj
      omega
  | succ n ih =>
    obtain ⟨A,step⟩ := P.step _ _ (radius_pos base i n) (initial_pos base i n)
      (spacing gap base i n) F ok
    choose tail bounds using fun a => ih _ (step.next a)
    exact ⟨Story.extend step tail, Story.bounds_extend step tail hC hη bounds⟩

include P gap hC hη in
/-- Assemble the required paired experiment. Each branch shares the
sampled state transitions between both systems, while the label tapes
are interpreted separately. -/
theorem experiment (hb : 0 ≤ b) (base : ℤ) (N : ℕ) :
    ∃ E : Experiment D m base N, E.Estimates p b C ρ η := by
  choose A good using fun i : Fin m => P.histories gap hC hη base i (N+1) (fresh R)
    (P.start _ (initial_pos ..))
  let E : Experiment D m base N :=
    ⟨fun i => (A i).Ω,fun i => (A i).finite,fun i => (A i).w,fun i => (A i).pos,
      fun i => (A i).norm,fun i a s => ((A i).out a).schedule s⟩
  refine ⟨E, ?_, ?_⟩
  · intro i x j k _ hk rel
    exact (good i).persistence x (20 * radius base i j) k (by omega)
      (mul_pos (by norm_num) (radius_pos ..)) rel
  · intro i x y j hj lo hi
    refine ((good i).success x y j (by omega) lo hi).trans ?_
    exact mass_mono (A i).pos fun a h => ((A i).out a).hit hb hj h

#print axioms Draw.prob_congr
#print axioms Draw.prob_first
#print axioms Story.extend
#print axioms Story.first
#print axioms Story.bounds_extend
#print axioms initial_pos
#print axioms spacing
#print axioms histories
#print axioms experiment

end Policy
end Root.Links
end GNRS.Column
