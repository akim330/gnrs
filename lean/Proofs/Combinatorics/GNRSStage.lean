import Proofs.Combinatorics.GNRSCalibration
import Proofs.Combinatorics.GNRSDistances
import Proofs.Combinatorics.GNRSRealRoot

/-!
# Supplying the partition laws, mesh and numerical hypotheses

For any tight finite graph excluding the prescribed clique, construct the
data of the changing-lengths selection. The sample types of both partition
laws are fixed Boolean words. The levels and the mesh can depend on the
graph, whereas every constant was chosen in `GNRSCalibration` first.
The tolerance `θ` is any positive real. It is a parameter here and must
match the tolerance in the eventual radial cut theorem.
-/

noncomputable section
open scoped Classical
namespace GNRS.Changing
open Calibration Chop Trace Windows SimpleGraph Finset

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} {θ : ℝ}

/-- The initial mesh retains the original vertices and the breakpoints
of the root distance. We leave room to include arbitrary extra tests. -/
structure Stage (T : Tight G) (P : Parameters k θ) (o : V) where
  hk : 4 ≤ k
  ex : ¬ Problem.Minor (⊤ : SimpleGraph (Fin k)) G
  levels : Finset ℕ
  tests : Finset ℕ
  keep : ∀ j ∈ levels, ∀ n ≤ j, n ∈ tests
  mesh : Finset T.Point
  vertices : ∀ v, T.network.pt v ∈ mesh
  breaks : T.rootMarks o ⊆ mesh
  cover : ∀ j ∈ levels, ∀ n ∈ tests, ∀ x : T.Point, ∃ y ∈ mesh,
    dist x y ≤ ε k * Table.radius P.K j n / 10000

  fine_net : ∀ x : T.Point, ∃ y ∈ mesh, dist x y < 1 / 100

namespace Stage
variable {T : Tight G} {P : Parameters k θ} {o : V}

/-- Retain tests at all indices up to each input level, including the
level itself. The additional fixed net will be used after normalization
of demand sizes. -/
theorem exists_uniform (T : Tight G) (P : Parameters k θ) (o : V)
    (hk : 4 ≤ k) (ex : ¬ Problem.Minor (⊤ : SimpleGraph (Fin k)) G)
    (L : Finset ℕ) (W : Finset T.Point) :
    ∃ B : Stage T P o, B.levels = L ∧ W ⊆ B.mesh := by
  let U := L.biUnion fun j => range (j + 1)
  obtain ⟨W', hw, _, fine⟩ := T.finite_net W (by norm_num : (0 : ℝ) < 1 / 100)
  obtain ⟨S, hs, hm, hv, hc⟩ := T.root_mesh o W' L U P.K (eps_pos k)
  refine ⟨⟨hk, ex, L, U, ?_, S, hv, hm, hc, ?_⟩, rfl, hw.trans hs⟩
  · exact fun j hj n hn => mem_biUnion.mpr ⟨j, hj, mem_range.mpr (Nat.lt_succ_of_le hn)⟩
  · intro x
    obtain ⟨y, hy, hd⟩ := fine x
    exact ⟨y, hs hy, hd⟩

variable (B : Stage T P o)

/-- Both partition laws take values in the same finite sample type, but
they can have different labels on each trial. -/
def setup : Setup T.Point B.mesh (Word k) (Word k) B.mesh where
  levels := B.levels
  tests := B.tests
  retained := B.keep
  V := B.mesh
  o := T.network.pt o
  h := T.network.h
  lip := T.lipschitz
  K := P.K
  a := a k
  γ := a k / 100
  ε := ε k
  C₀ := C₀ k
  π := prob k
  b := P.b
  A := A k
  κ := P.κ
  J := P.J
  M := P.M
  H := P.H
  tilt := a_pos k
  tilt_le := a_le k
  tilt_small := slope k
  tol := div_pos (a_pos k) (by norm_num)
  tol_small := by linarith only [a_pos k]
  eps := eps_pos k
  eps_le := eps_le k
  diam := C₀_ge k
  pad := prob_pos k
  b_pos := P.b_pos
  transfer := P.transfer_le
  slack := P.slack
  wide := A_ge k
  fit := P.fit_le
  J_ge := P.J_ge
  M_ge := P.M_one
  H_ge := P.H_ge
  payment := P.payment
  coarse j n := (T.mesh_partitions B.mesh B.vertices B.hk B.ex
    (mul_pos (C₀_pos k) (Table.radius_pos P.K j n)) (by rw [← mul_assoc, C₀_scale])).some
  fine j n := (T.mesh_partitions B.mesh B.vertices B.hk B.ex
    (div_pos (Table.radius_pos P.K j n) (by norm_num)) (by unfold ε; exact le_of_eq (by ring))).some
  mesh := B.cover

/-- The coefficient used by the walk theorem is definitionally the
one used in choosing the shortening rate. -/
def rates : Rates B.setup where
  τ := P.τ
  cap := P.cap
  m := P.m
  positive := P.positive
  tol := P.tol
  rate := P.rate
  slow := P.slow
  absorb := P.absorb
  small := P.small
  band := P.band
  last := P.last

#print axioms exists_uniform
#print axioms setup
#print axioms rates

end Stage
end GNRS.Changing
