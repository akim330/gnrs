import Proofs.Combinatorics.GNRSProbeLaw
import Proofs.Combinatorics.GNRSSelectedCenters
import Proofs.Combinatorics.GNRSWalkGeometry

/-!
# One probe law for demand selection and walk records

At a fixed pair of scales in §§2–5 of `Research/GNRSChangingLengths.md`,
use the same sign, partitions and bits to define the success and record
probabilities. Given an oriented window, `joint_event_bound` singles out
a subset of outcomes and one part per outcome. The record probability
already counts each such outcome whenever this particular part works.
-/

noncomputable section
namespace GNRS.ProbeLaw

open Windows Windows.SelectedCenters

variable {X κ Ω Ψ ι : Type*} [PseudoMetricSpace X] [DecidableEq ι] [Fintype ι]
  {V : Finset X} {π ε C₀ ℓ : ℝ}
  (D : PartitionLaw X κ Ω V (C₀ * ℓ) (8 * ℓ) π)
  (F : PartitionLaw X ι Ψ V (ℓ / 8) (ε * ℓ) π)
  (h : X → ℝ) (hh : LipschitzWith 1 h)

/-- Draw both partitions, the bits and the height sign before choosing any
walk. Only coarse cells represented by a mesh vertex enter the test. -/
def experiment : Experiment X (Sample Ω Ψ ι) where
  outcomes := outcomes D F
  mass := weight D F
  parts z := D.cell z.2.1 '' (↑V : Set X)
  probe z := ProbeRise.tiltedHeight (if z.1 then h else -h) (cone F z)
  nonneg := weight_nonneg D F
  contraction := by
    intro z _ C _
    apply ProbeRise.height_contraction _ (probe_lipschitz _ _) C
    split
    · exact hh
    · exact hh.neg

/-- Normalization is inherited from the product of the four finite laws. -/
theorem experiment_total :
    ∑ z ∈ (experiment D F h hh).outcomes, (experiment D F h hh).mass z = 1 :=
  weight_total D F

/-- Finiteness of the mesh gives a finite family of parts even for an
infinite ambient space or an infinite coarse label type. -/
theorem experiment_parts_finite (z : Sample Ω Ψ ι)
    (_hz : z ∈ (experiment D F h hh).outcomes) :
    ((experiment D F h hh).parts z).Finite :=
  V.finite_toSet.image (D.cell z.2.1)

/-- For any allowed orientation and either prescribed sign, the same
experiment supplies the successful subfamily used by `batch_estimate`.
The chosen mesh vertex `p` witnesses membership in the sampled family of
parts. Agreement of the signs gives equality of probes on all of `X`. -/
theorem joint_batch {Q : ℝ → X} {o : X} {e : ℝ → ℝ} {H : X → ℝ} {L a R : ℝ}
    (W : ProbeRise.Window (Q ∘ e) R)
    (hπ : 0 < π) (hε : 0 < ε) (hε' : ε ≤ 1 / 8)
    (hℓ : 0 < ℓ) (hR : 0 ≤ R) (hfit : 4 * C₀ * ℓ ≤ 32 * R)
    (hmesh : ∀ s ∈ Set.Icc (-(32 * R)) 0, ∃ w ∈ V, dist ((Q ∘ e) s) w ≤ ε * ℓ / 10000)
    (hsign : H = h ∨ H = -h) :
    Nonempty (Batch (Sample Ω Ψ ι) Q o (↑V) e H
      ((experiment D F h hh).record Q o (↑V) a R ℓ L) L a ε C₀ ℓ R
      (π * π / 2 * (1 / (2 : ℝ) ^ (⌈64 * C₀ / ε⌉₊ + 2)))) := by
  obtain ⟨p, hp, S, hS, hmass, hgood⟩ :=
    joint_event_bound D F W hπ hε hε' hℓ hR hfit hmesh hsign
  refine ⟨{
    chosen := S
    mass := weight D F
    cone := cone F
    part := fun z => D.cell z.2.1 p
    nonneg := fun z hz => weight_nonneg D F z (hS hz)
    success := hmass
    lip := fun z hz => (hgood z hz).2.2
    event := fun z hz => (hgood z hz).2.1
    counted := ?_
  }⟩
  -- Selecting one part per outcome gives a lower bound on the union,
  -- even if other parts of the same partition can also witness a record.
  refine (experiment D F h hh).counted (C := fun z => D.cell z.2.1 p)
    (u := fun z => ProbeRise.tiltedHeight H (cone F z) (D.cell z.2.1 p))
    hS (fun _ _ => ⟨p, hp, rfl⟩) ?_
  intro z hz
  rw [← (hgood z hz).1]
  rfl

#print axioms experiment
#print axioms experiment_total
#print axioms experiment_parts_finite
#print axioms joint_batch

end GNRS.ProbeLaw
