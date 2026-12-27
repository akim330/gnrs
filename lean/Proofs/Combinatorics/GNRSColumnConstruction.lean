import Proofs.Combinatorics.GNRSColumnSchedule
import Proofs.Combinatorics.GNRSColumnTree

/-!
# From local estimates to the planar radial law

`LocalConstruction` asks for the two probabilistic one-step estimates
of the pinned `assembly.tex` on actual finite schedules. Eligibility
is tested on the entire column ball. Success is tested immediately
after the designated step. In particular there is no assumed bound
on any final cut cost. All output laws use the same executions that
witness these estimates.

The construction of these random updates from the two excluded
minors is proved in `GNRSColumnPlanarRadial`.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column
open SimpleGraph Problem Trace Separation Finset

universe u
variable {V : Type u} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Links} {m N : ℕ} {base : ℤ} {p b C ρ η : ℝ}

namespace Root.Links

/-- One distribution on the paired executions for each residue class.
Their label spaces need not be identified. -/
structure Experiment (D : R.Links) (m : ℕ) (base : ℤ) (N : ℕ) where
  /-- Outcomes include all adaptive choices made in the schedule. -/
  Ω : Fin m → Type
  finite : ∀ i, Fintype (Ω i)
  /-- Final branch probabilities. -/
  w : ∀ i, Ω i → ℝ
  pos : ∀ i j, 0 ≤ w i j
  norm : ∀ i, ∑ j : Ω i, w i j = 1
  /-- System zero is refined, system one remains unrefined. -/
  seq : ∀ i, Ω i → Fin 2 → Schedule D base i N

attribute [instance] Experiment.finite

namespace Experiment
variable (E : Experiment D m base N)

/-- The 20r-ball lies in a single chart in each system at frame k. -/
def common (i : Fin m) (x : V) (r : ℝ) (k : ℕ) (a : E.Ω i) : Prop :=
  ∀ s, ((E.seq i a s).state k).common D.metric (Schedule.point R x) (20 * r)

/-- The step itself must pay in at least one of the two systems. -/
def hit (i : Fin m) (b : ℝ) (x y : V) (j : ℕ) (a : E.Ω i) : Prop :=
  ∃ s : Fin 2, (E.seq i a s).Hit (decide (s = 0)) b x y j

/-- The immediate estimates. The bound on the joint mass lost is
implied by the conditional split probability given the past. -/
structure Estimates (p b C ρ η : ℝ) : Prop where
  /-- At a coarser step k, the ball of a designated pair may split. -/
  persistence : ∀ i x j k, j < k → k ≤ N → 20 * radius base i j / radius base i k ≤ ρ →
    mass (E.w i) (fun a => E.common i x (radius base i j) (k+1) a ∧
      ¬ E.common i x (radius base i j) k a) ≤ C * (20 * radius base i j / radius base i k + η)
  /-- Enough of the eligible outcomes pay at the designated scale. -/
  success : ∀ i x y j, j ≤ N → radius base i j ≤ distance G l x y →
    distance G l x y < 2 * radius base i j →
    p * mass (E.w i) (E.common i x (radius base i j) (j+1)) ≤
      mass (E.w i) (E.hit i b x y j)

variable [Fintype V] (gap : 200000000000 < (2 : ℝ)^m)

/-- Use the two final systems on the very same execution branch. -/
def batch : Batch G l o m where
  Ω := E.Ω
  finite := E.finite
  w := E.w
  pos := E.pos
  norm := E.norm
  output i a s := ((E.seq i a s).process gap).sample (decide (s = 0))

include gap in
/-- Transfer the immediate tests to a scale trial, including all
subsequent damage to the two endpoints and the tip. -/
theorem trial (h : E.Estimates p b C ρ η) (hC : 0 ≤ C) (hr : 0 < ρ)
    (large : 20 / ρ < (2 : ℝ)^m) (mesh : ∀ k ≤ N, η ≤ (((2 : ℝ)^m)⁻¹)^k)
    {i : Fin m} {j : ℕ} {x y : V} (hj : j ≤ N)
    (lo : radius base i j ≤ distance G l x y) (hi : distance G l x y < 2 * radius base i j) :
    Trial (2 ^ m) p b C 1 (distance G l x y) (E.w i)
      (fun a => (E.batch gap).both i a x y) := by
  refine trial_of_scales hC hj lo hi mesh
    (fun k => E.common i x (radius base i j) (j + k + 1)) (E.hit i b x y j) ?_ ?_
    (h.success i x y j hj lo hi) ?_
  · intro a s
    rw [Nat.add_sub_of_le hj]
    exact fun v _ => (E.seq i a s).one v _
  · intro k hk
    rw [Nat.add_assoc j k 1]
    exact h.persistence i x j (j + (k+1)) (by omega) (by omega)
      (small_ball hr large base i j k).le
  · rintro a ⟨s, hs⟩
    obtain ⟨cert, good, damage, last⟩ := (E.seq i a s).survives gap hj hs
    refine ⟨cert, good, damage, last.trans ?_⟩
    unfold Batch.both
    exact single_le_sum (fun t _ => ((E.batch gap).output i a t).system.law.nonneg x y)
      (mem_univ s)

#print axioms batch
#print axioms trial
end Experiment
end Root.Links
open Root.Links

/-- The input for the schedule average. One
set of constants works for all hosts, lengths, roots and schedules.
Trees need no construction. The mesh may be taken arbitrarily small. -/
def LocalConstruction : Prop :=
  ∃ p b C ρ ε : ℝ, 0 < p ∧ 0 < b ∧ 0 ≤ C ∧ 0 < ρ ∧ 0 < ε ∧
    ∀ (m : ℕ), 200000000000 < (2 : ℝ)^m → 20 / ρ < (2 : ℝ)^m →
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), TwoExcluded G → G.Connected → ¬ G.IsTree →
    ∀ l, Lengths G l → ∀ (o : V) (base : ℤ) (N : ℕ) (η : ℝ), 0 < η → η < ε →
    ∃ (R : Root G l o) (D : R.Links) (E : Experiment D m base N), E.Estimates p b C ρ η

/-- Keep the directed constant from the detector explicit. The common
lower factor is fixed before seeing the graph. -/
theorem radialLaw_six_of_local (localData : LocalConstruction.{u}) :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧
      ∀ (W : Type u) [Fintype W] (F : SimpleGraph W), TwoExcluded F → RadialLaw F β 6 := by
  obtain ⟨p, b, C, ρ, ε, hp, hb, hC, hr, he, make⟩ := localData
  obtain ⟨m, S, bound⟩ := exists_spacing hb hC (by norm_num : (0 : ℝ) ≤ 1)
    (max 200000000000 (20 / ρ))
  obtain ⟨gap, large⟩ := max_lt_iff.mp bound
  have hm := S.count
  let β := min 1 (p * b / (16 * (m : ℝ)))
  have cap : β ≤ 1 := min_le_left _ _
  refine ⟨β, by unfold β; positivity, cap, ?_⟩
  intro W _ F excluded gc len hl root
  by_cases tree : F.IsTree
  · obtain ⟨L, height, upper, lower, drops⟩ := radialLaw_tree tree gc len hl root
    refine ⟨L, height, upper, fun x y => ?_, fun x hx r h => ?_⟩
    · exact (mul_le_mul_of_nonneg_right cap (hl.dist_nonneg gc _ _)).trans (lower x y)
    · exact (drops x hx r h).trans (by linarith)
  obtain ⟨base, N, covers⟩ := schedules hm (distance F len)
  obtain ⟨η, hη, fine, mesh⟩ := Separation.mesh m N he
  obtain ⟨R, D, E, est⟩ := make m gap large W F excluded gc tree len hl root base N η hη fine
  let B := E.batch gap
  have all := B.controlled gc hl hm
  refine ⟨B.law hm, all.height, all.upper, ?_, all.union⟩
  intro x y
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (hl.dist_nonneg gc x y)).trans
    (B.lower S hp ?_ x y)
  intro a z hz
  obtain ⟨i, j, hj, lo, hi⟩ := covers a z hz
  exact ⟨i, E.trial gap est hC hr large mesh hj lo hi⟩

/-- Package the directed bound in the shared interface. -/
theorem planarRadial_of_local (localData : LocalConstruction.{u}) : PlanarRadial.{u} := by
  obtain ⟨β,positive,cap,laws⟩ := radialLaw_six_of_local localData
  exact ⟨β,6,positive,cap,by norm_num,laws⟩

#print axioms LocalConstruction
#print axioms radialLaw_six_of_local
#print axioms planarRadial_of_local

end GNRS.Column
