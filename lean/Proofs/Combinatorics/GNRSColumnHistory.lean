import Proofs.Combinatorics.GNRSColumnAction
import Proofs.Combinatorics.GNRSColumnConstruction

/-!
# From numerical histories to the two actual schedules

Indices count from the fine end. A history with n steps includes the
input frame n, followed by frames n-1 through 0. Prepending one choice
therefore keeps the entire finer history at its previous indices.
A run of N+1 steps uses a tape of depth N+1 in each system.
-/

noncomputable section
namespace GNRS.Column.Root.Links
open SimpleGraph Problem Separation

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Links} {m n j N : ℕ} {base : ℤ} {i : Fin m}
  {F : R.Duo} {a : R.Change}

/-- Deterministic numerical data for one branch of a schedule. -/
structure Story (D : R.Links) (base : ℤ) (i : Fin m) (n : ℕ) (F : R.Duo) where
  state : ℕ → R.Duo
  field : ℕ → R.Signal
  source : state n = F
  edit : ∀ j < n, ∀ s, Plane.Edit D.metric Prod.snd (radius base i j)
    (state (j+1) s) (state j s) (field j s)

namespace Story

def done (D : R.Links) (base : ℤ) (i : Fin m) (F : R.Duo) : Story D base i 0 F where
  state _ := F
  field _ s := (F s).field
  source := rfl
  edit _ h := by omega

/-- The head action agrees with the source of its sampled continuation. -/
def prepend (step : D.Legal (radius base i n) F a) (L : Story D base i n a.next) :
    Story D base i (n+1) F where
  state j := if n < j then F else L.state j
  field j := if j = n then a.P else L.field j
  source := ite_eq_left (Nat.lt_succ_self n)
  edit j hj s := by
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · simp only [Nat.lt_succ_self, lt_self_iff_false, ↓reduceIte, L.source]
      exact step s
    · simp only [not_lt.mpr lt.le, not_lt.mpr (Nat.succ_le_of_lt lt), lt.ne, ↓reduceIte]
      exact L.edit j lt s

variable (L : Story D base i (N+1) (fresh R))

/-- Before step j, at most N-j earlier height winners were recorded. -/
lemma depth (hj : j ≤ N) (s : Fin 2) :
    (L.state (j+1) s).Bounded (N-j) := by
  induction hj using Nat.decreasingInduction with
  | self =>
    rw [L.source,Nat.sub_self]
    exact Plane.start_bounded
  | of_succ j hj ih =>
    rw [show N-j = N-(j+1)+1 by omega]
    exact (L.edit (j+1) (by omega) s).bounded ih

/-- Interpret one step with its exact transient field, on the same
label space as every other step. -/
lemma recorded (hj : j ≤ N) (s : Fin 2) :
    Update D.metric Prod.snd (radius base i j)
      ((L.state (j+1) s).frame (N+1)) ((L.state j s).frame (N+1)) (L.field j s) :=
  (L.edit j (by omega) s).update fun v =>
    lt_of_le_of_lt (L.depth hj s v) (by omega)

/-- A full schedule in either system, with no change of label space. -/
def schedule (s : Fin 2) : Schedule D base i N where
  Label := (Tape.ofDepth (N+1)).Label
  measurable := (Tape.ofDepth (N+1)).measurable
  μ := (Tape.ofDepth (N+1)).μ
  Id := GNRS.Column.Mark
  state j := (L.state j s).frame (N+1)
  one _ _ := by rw [L.source]; rfl
  zero _ := by rw [L.source]; rfl
  step j hj := ⟨L.field j s, L.recorded hj s⟩

/-- Both tests survive recording. In particular, the barrier is
tested in the refined system independently of future choices. -/
theorem hit {x y : V} {b : ℝ} (hb : 0 ≤ b) (hj : j ≤ N)
    (h : D.Pays (radius base i j) b (L.state (j+1)) (L.field j) x y) :
    ∃ s : Fin 2, (L.schedule s).Hit (decide (s = 0)) b x y j := by
  cases h with
  | gap s same large =>
    exact ⟨s, Schedule.gap_hit _ (L.recorded hj s) same large⟩
  | tip q bar same name σ high =>
    exact ⟨0, Schedule.barrier_hit (L.recorded hj 0) hb bar same name σ high⟩

#print axioms done
#print axioms prepend
#print axioms depth
#print axioms recorded
#print axioms schedule
#print axioms hit
end Story
end GNRS.Column.Root.Links
