import Proofs.Combinatorics.GNRSWalkEstimate
import Proofs.Combinatorics.GNRSScaleInduction

/-!
# Passing from record tables to signed-walk loss

For §§5–6 of `Research/GNRSChangingLengths.md`, identify the arclength
integral in (13) with the linear functional used by the scale induction.
A table may have more levels than the prefix at which (8) is known.
Only the consecutive piece corresponding to that prefix needs to represent
the walk profiles and satisfy (12). Tests and marks can use the full table.

The data are local to each walk and prefix. The constants in the record
estimate must work simultaneously for all of them. No existence of a
minimizer, or choice of a common table for different walks, is needed.
-/

noncomputable section

namespace GNRS.Changing.Walks

open Finset MeasureTheory GNRS.AffineEnergy GNRS.RecordBlocks GNRS.Windows

variable {X W : Type*} [MetricSpace X] (G : Walks X W) (S : Scales X)

/-- The dyadic columns in `B` correspond exactly to the occupied radii
through `R`. The agreement is for each profile integrated over the original
arclength interval, with no bound on the integral required. -/
structure Represents (R : ℝ) (p : W) (T : Table) (B : Finset ℕ) : Prop where
  length : T.L = G.len p
  piece : Consecutive T.levels B
  radii : S.through R = B.image scale
  profile : ∀ j ∈ B, G.ds p (S.ψ (scale j)) = ∫ t in Set.Icc 0 T.L, T.w j t

variable {G S} {R : ℝ} {p : W} {T : Table} {B : Finset ℕ}

/-- Construct the integral agreement from an arclength parametrization
`Q`. Neither the path nor its profile needs to agree with the table off
the walk, where the table is extended by zero. -/
theorem Represents.of_path (Q : ℝ → X) (length : T.L = G.len p)
    (piece : Consecutive T.levels B) (radii : S.through R = B.image scale)
    (ds : ∀ j ∈ B, G.ds p (S.ψ (scale j)) =
      ∫ t in Set.Icc 0 (G.len p), S.ψ (scale j) (Q t))
    (weights : ∀ j ∈ B, ∀ t ∈ Set.Icc 0 T.L, T.w j t = S.ψ (scale j) (Q t)) :
    G.Represents S R p T B := by
  refine ⟨length, piece, radii, ?_⟩
  intro j hj
  rw [ds j hj, ← length]
  exact setIntegral_congr_fun measurableSet_Icc fun t ht => (weights j hj t ht).symm

/-- Membership in the represented prefix supplies the radius bound in
`Table.estimate`, even if there are gaps among occupied levels. -/
theorem Represents.through (h : G.Represents S R p T B) (j : ℕ) (hj : j ∈ B) :
    scale j ≤ R := by
  have hm : scale j ∈ S.through R := h.radii.symm ▸ mem_image_of_mem scale hj
  exact (mem_filter.mp hm).2

/-- Reindex the sum of profiles without multiplicities, apply linearity
of `ds`, and pass from the interval to the line using the zero extensions.
Each column is integrable by the table bounds, so the finite sum can be
taken through the Bochner integral. -/
theorem Represents.mass (h : G.Represents S R p T B) :
    G.ds p (S.mass (S.through R)) = T.mass B := by
  have mono : StrictMono scale := pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)
  rw [Scales.mass, h.radii, sum_image mono.injective.injOn, map_sum, Table.mass,
    integral_finsetSum B (f := T.w) (fun _ hj => T.weight_int (h.piece.subset hj))]
  refine sum_congr rfl fun j hj => ?_
  rw [h.profile j hj]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (T.zero j (h.piece.subset hj))

variable (G S)

/-- At each occupied cutoff and on every walk satisfying (8), the local
data consist of a table, its relevant columns and the two contractions.
The window condition is (12) at the particular test selected by the center.
The parameters `M`, `J`, `H` are fixed across the scale induction. -/
def HasTables (K : ℕ) (γ C M J H : ℝ) : Prop :=
  ∀ R ∈ S.radii, ∀ p, G.Local R p →
    ∃ (T : Table) (B : Finset ℕ) (F D : ℝ → ℝ),
      G.Represents S R p T B ∧ T.M = M ∧ T.J = J ∧ T.H = H ∧
      OnWalk F T.L ∧ OnWalk D T.L ∧ T.HasMarks ∧ T.LocalRecords B F D K γ C

variable {K : ℕ} {γ C M J H : ℝ}

/-- Equation (13) in the form consumed by the scale induction. Its
coefficient depends only on the fixed parameters other than `H`. -/
theorem recordEstimate_of_tables (hγ : 0 < γ) (hC : 0 ≤ C)
    (tables : G.HasTables S K γ C M J H) :
    G.RecordEstimate S (Table.coefficient K γ C M J) H := by
  intro R hR p hp
  obtain ⟨T, B, F, D, rep, hM, hJ, hH, hF, hD, marks, records⟩ := tables R hR p hp
  have bound := T.estimate hF hD hγ hC records rep.piece marks (S.pos R hR).le rep.through
  rw [hM, hJ, hH, rep.length, ← rep.mass] at bound
  exact bound

/-- Equation (14) with the explicit coefficient from the integrated
window argument. The walk minimizes the full signed cost. The upper
radius `R` can be arbitrary and the scale list may be empty. -/
theorem total_loss_of_tables (hγ : 0 < γ) (hC : 0 ≤ C)
    (tables : G.HasTables S K γ C M J H)
    (hH : 0 < H) (absorb : 2 * Table.coefficient K γ C M J ≤ H)
    (small : 2 * S.cap * Table.coefficient K γ C M J ≤ S.τ)
    (hp : G.Minimizes S p) (hR : 0 ≤ R) (hmax : ∀ r ∈ S.radii, r ≤ R) :
    G.loss S S.radii p ≤ S.τ * (G.len p + R) :=
  G.total_loss S hH absorb small (G.recordEstimate_of_tables S hγ hC tables) hp hR hmax

#print axioms Represents.of_path
#print axioms Represents.through
#print axioms Represents.mass
#print axioms recordEstimate_of_tables
#print axioms total_loss_of_tables

end GNRS.Changing.Walks
