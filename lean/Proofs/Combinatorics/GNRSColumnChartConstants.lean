import Proofs.Combinatorics.GNRSColumnChartPersistence

/-!
# Uniform constants for one-step persistence

Both clipping modes use the same upper bound on their conditional
loss. The two height offsets are tested before exposing the clipping
table. Their loss is added by a union bound, without any assumption
on the two offset coordinates. Here t is the physical radius and
η the allowance for a single mesh step. None of the constants depend
on the graph, number of current groups, or number of previous updates.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root.Contour
open Region Separation Finset

variable {m : ℕ} {r t η : ℝ}

/-- A single mesh can be used for endpoint grids and height shifts. -/
def mesh (η : ℝ) := max 10000 ⌈1/η⌉₊

lemma mesh_spec (hη : 0 < η) :
    0 < mesh η ∧ 10000 ≤ mesh η ∧ 1/(mesh η : ℝ) ≤ η := by
  have large : 10000 ≤ mesh η := le_max_left _ _
  have pos : 0 < mesh η := by omega
  have le : 1/η ≤ (mesh η : ℝ) :=
    (Nat.le_ceil (1/η)).trans (Nat.cast_le.mpr (le_max_right _ _))
  exact ⟨pos,large,(div_le_iff₀ (by positivity : 0 < (mesh η : ℝ))).mpr
    ((div_le_iff₀' hη).mp le)⟩

/-- Contributions from candidate comparisons, in units of t/r + η. -/
def comparisonK (N κ : ℝ) := N^2 * 10^56 * (4/κ + 1)

def broadCount : ℝ := (1 : ℝ) * (6*(generations (1/10^26)+1)+1 : ℕ) + 1

def narrowCount : ℝ := (1600000002 : ℝ) * (6*(generations (1/10)+1)+2 : ℕ) + 1

def clipK : ℝ :=
  comparisonK broadCount (1/10^70) + comparisonK narrowCount (1/10^106)

/-- A band width r/d costs at most 2d + 1 in the same units. -/
def stepC : ℝ := (2*10^64 + 1) + (2*10^100 + 1) + clipK

theorem clipK_nonneg : 0 ≤ clipK := by unfold clipK comparisonK; positivity

theorem stepC_nonneg : 0 ≤ stepC := by
  have h := clipK_nonneg
  unfold stepC
  positivity

variable (hr : 0 < r) (ht : 0 < t) (hm : 0 < m) (fine : 1/(m : ℝ) ≤ η)

include hr ht hm fine in
lemma cost_le (N : ℝ) {κ : ℝ} (hk : 0 < κ) :
    N^2 * (4*(t/κ) + r/m) / (r/10^56) ≤ comparisonK N κ * (t/r + η) := by
  have pos : 0 ≤ η := le_trans (by positivity) fine
  have eq : N^2 * (4*(t/κ) + r/m) / (r/10^56) =
      (N^2 * 10^56) * ((4/κ)*(t/r) + 1/m) := by
    field_simp
  rw [eq,comparisonK,mul_assoc (N^2 * 10^56)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [fine,show 0 ≤ 4/κ*η by positivity,show 0 ≤ t/r by positivity]

include hr ht hm fine in
theorem main_bound :
    ((1 : ℝ) * (6*(generations (1/10^26)+1)+1 : ℕ) + 1)^2 *
      (4*(t/(1/10^70)) + r/m) / (r/10^56) ≤ clipK * (t/r + η) := by
  have pos : 0 ≤ η := le_trans (by positivity) fine
  apply (cost_le hr ht hm fine broadCount (by norm_num : (0 : ℝ) < 1/10^70)).trans
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
    (by unfold comparisonK; positivity)) (by positivity)

include hr ht hm fine in
theorem secondary_bound :
    ((1600000002 : ℝ) * (6*(generations (1/10)+1)+2 : ℕ) + 1)^2 *
      (4*(t/(1/10^106)) + r/m) / (r/10^56) ≤ clipK * (t/r + η) := by
  have pos : 0 ≤ η := le_trans (by positivity) fine
  apply (cost_le hr ht hm fine narrowCount (by norm_num : (0 : ℝ) < 1/10^106)).trans
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
    (by unfold comparisonK; positivity)) (by positivity)

include hr ht hm fine in
lemma shift_cost {d : ℝ} (hd : 0 < d) :
    (2*t + Tiling.step (r/d) m) / (r/d) ≤ (2*d + 1) * (t/r + η) := by
  have pos : 0 ≤ η := le_trans (by positivity) fine
  have le : 1 / (m + 1 : ℝ) ≤ η :=
    (one_div_le_one_div_of_le (by positivity) (by linarith only : (m : ℝ) ≤ m + 1)).trans fine
  have eq : (2*t + Tiling.step (r/d) m) / (r/d) =
      (2*d)*(t/r) + 1/(m + 1 : ℝ) := by
    unfold Tiling.step
    field_simp
  rw [eq]
  linarith only [le,show 0 ≤ 2*d*η by positivity,show 0 ≤ t/r by positivity]

/-- A union bound that includes all draws even when the same slot
is tested in both events. -/
lemma either_mass {Ω : Type*} [Fintype Ω] (L M : Ω → Prop) :
    mass Separation.uniform (fun a => L a ∨ M a) ≤
      mass Separation.uniform L + mass Separation.uniform M := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have nn : 0 ≤ Separation.uniform i := by unfold Separation.uniform; positivity
  by_cases l : L i <;> by_cases h : M i <;> simp [l,h,nn]

include hr ht hm fine in
/-- Add the probability of either exceptional height tiling to the
common conditional estimate for all post-tiling draws. -/
theorem step_bound {I : Type*} [Fintype I] [DecidableEq I] (i j : I) (height : ℝ) :
    mass Separation.uniform (fun a : Noises I m =>
      Boundary (Tiling.step (r/10^64) m) height t (a i) ∨
        Boundary (Tiling.step (r/10^100) m) height t (a j)) +
      clipK * (t/r + η) ≤ stepC * (t/r + η) := by
  have l := (Tiling.estimate i m (by positivity : 0 < r/10^64) height ht.le).trans
    (shift_cost hr ht hm fine (d := 10^64) (by positivity))
  have h := (Tiling.estimate j m (by positivity : 0 < r/10^100) height ht.le).trans
    (shift_cost hr ht hm fine (d := 10^100) (by positivity))
  rw [stepC,add_mul,add_mul (2*10^64 + 1)]
  exact add_le_add_left ((either_mass _ _).trans (add_le_add l h)) _

#print axioms mesh_spec
#print axioms clipK_nonneg
#print axioms stepC_nonneg
#print axioms cost_le
#print axioms main_bound
#print axioms secondary_bound
#print axioms shift_cost
#print axioms either_mass
#print axioms step_bound
end GNRS.Column.Root.Contour
