import Proofs.Combinatorics.GNRSAssemblyRefreshKernel

/-!
# Sampling one sign of a prepared slot table

Build both transition matrices at every input, then sample the whole
tree once. Every vertex is assigned a consistent bit and every pair in
a bag has the exact summed sweep cost. The conditional formula below
keeps a parent-side bit while integrating a child state, whichever
branch contains the parent-side occurrence.
-/

noncomputable section
namespace GNRS.Assembly.Refresh
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {n m : ℕ}
  {T : Decomposition G n} {g : Grid}
  {F : Fin (n+1) → Fin m → V → ℝ} {S : Fin (n+1) → Finset (Fin m)}

/-- The threshold interval boundaries at one input for all slots. -/
def cuts (T : Decomposition G n) (F : Fin (n+1) → Fin m → V → ℝ) (i : Fin (n+1)) :=
  Grid.levels (T.input i) (F i)

/-- The update kernel followed by the interval kernel. -/
def transitions (T : Decomposition G n) (g : Grid) (F : Fin (n+1) → Fin m → V → ℝ)
    (B : Fin (n+1) → Kernel (g.weight m)) (i : Fin (n+1)) : Kernel (g.weight m) :=
  (B i).chain (g.interval (cuts T F i))

/-- One sign of a prepared tree. The transition at zero is immaterial
because the root starts from the prescribed marginal. -/
structure Sample (T : Decomposition G n) (g : Grid)
    (F : Fin (n+1) → Fin m → V → ℝ) (S : Fin (n+1) → Finset (Fin m)) where
  /-- Exact sweep weights at all levels. -/
  exactAt : ∀ i, g.Exact (F i)
  /-- First redraw at each station. -/
  update : Fin (n+1) → Kernel (g.weight m)
  first : ∀ i, i ≠ 0 → g.First (T.input i) (S i) (F (T.parent i)) (F i) (update i)
  /-- Off the updated slots even the scalar stays fixed. -/
  unchanged : ∀ i, i ≠ 0 → ∀ p ∉ S i, F i p = F (T.parent i) p
  /-- Joint measure on full histories, with the two transitions composed. -/
  R : Joint n (g.State m)
  real : R.Realizes T (transitions T g F update) n

namespace Sample

/-- Every compatible deterministic preparation admits this simultaneous
sampling, regardless of the number or depth of its branches. -/
theorem exists_sample (exactAt : ∀ i, g.Exact (F i))
    (steps : ∀ i, i ≠ 0 → Slots.Averaged (T.input i) (S i) (F (T.parent i)) (F i)) :
    Nonempty (Sample T g F S) := by
  have update (i : Fin (n+1)) : ∃ B, i ≠ 0 →
      g.First (T.input i) (S i) (F (T.parent i)) (F i) B := by
    by_cases hi : i = 0
    · exact ⟨g.interval (cuts T F i), fun h => (h hi).elim⟩
    obtain ⟨B,ok⟩ := g.first (steps i hi) (exactAt _) (exactAt _)
    exact ⟨B,fun _ => ok⟩
  choose B hB using update
  obtain ⟨R,real⟩ := Joint.exists_joint T (transitions T g F B) (fun a => (g.pos _ a.2.2).le)
  exact ⟨exactAt,B,hB,fun i hi => (steps i hi).1,R,real⟩

variable (A : Sample T g F S)

/-- Every sampled state gives one threshold labeling. -/
def law : Law V := A.R.law T (fun i => g.label (F i))

theorem legal : Legal T (transitions T g F A.update) (fun i => g.label (F i)) :=
  fun i hi => g.first_interval_same (A.first i hi)

/-- Unnormalized one-mass, summing over all slots of the sign. -/
theorem oneMass {i : Fin (n+1)} {x : V} (hx : x ∈ T.bag i) :
    A.law.oneMass x = ∑ p, (g.M + F i p x) := by
  rw [law, A.real.oneMass A.legal hx, Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  rw [← (g.exact_sweep (A.exactAt i p)).oneMass x]
  change (∑ t : g.atoms, g.w t * (if decide (t.val < F i p x) then 1 else 0)) =
    (∑ t : g.atoms, if decide (t.val < F i p x) then g.w t else 0)
  simp only [mul_ite, mul_one, mul_zero]

/-- Every common-bag cost is the sum of the signed scalar distances. -/
theorem cost {i : Fin (n+1)} {x y : V} (hx : x ∈ T.bag i) (hy : y ∈ T.bag i) :
    A.law.cost x y = ∑ p, |F i p x - F i p y| := by
  rw [law, A.real.bag_cost A.legal hx hy, Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  rw [← (g.exact_sweep (A.exactAt i p)).cost x y]
  change _ = ∑ t : g.atoms,
    if decide (t.val < F i p x) = decide (t.val < F i p y) then 0 else g.w t
  refine sum_congr rfl fun t _ => ?_
  simp only [Grid.weight, Grid.label, errorBit]
  split_ifs <;> simp_all

/-- Expectation of a test retaining the parent-side bit at j and
reading the full threshold state at i. -/
def joint (j : Fin (n+1)) (y : V) (i : Fin (n+1)) (H : Bool → g.State m → ℝ) : ℝ :=
  A.R.avg fun r => H (g.label (F j) (A.R.state r j) y) (A.R.state r i)

/-- Evaluate a cross-bag cost as a joint test. -/
theorem joint_cost {j i : Fin (n+1)} {y z : V} (hy : y ∈ T.bag j) (hz : z ∈ T.bag i) :
    A.law.cost y z = A.joint j y i (fun b a => errorBit b (g.label (F i) a z)) :=
  A.real.cost A.legal hy hz

/-- Integrate a child state backwards with the parent-side bit intact. -/
theorem pull {j i : Fin (n+1)} (out : ¬ T.Below j i) (y : V) (H : Bool → g.State m → ℝ) :
    A.joint j y i H =
      A.joint j y (T.parent i) (fun b => (transitions T g F A.update i).act (H b)) :=
  A.real.across i j (by omega) (by omega) out (fun a => H (g.label (F j) a y))

/-- A lower bound independent of the parent-side bit after the first
draw can be charged against the exact outgoing marginal. -/
theorem charge {j i : Fin (n+1)} (out : ¬ T.Below j i) (y : V)
    (H : Bool → g.State m → ℝ) (q : g.State m → ℝ)
    (lower : ∀ b s, q s ≤ (g.interval (cuts T F i)).act (H b) s) :
    ∑ s, g.weight m s * q s ≤ A.joint j y i H := by
  rw [A.pull out, ← (A.update i).integral q,
    ← A.real.marginal (T.parent i) (by omega) ((A.update i).act q)]
  refine A.R.mono fun r => ?_
  simp only [transitions, Kernel.chain_act]
  exact (A.update i).mono (lower _) _

#print axioms exists_sample
#print axioms legal
#print axioms oneMass
#print axioms cost
#print axioms joint_cost
#print axioms pull
#print axioms charge

end Sample
end GNRS.Assembly.Refresh
