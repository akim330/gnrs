import Proofs.Combinatorics.GNRSChopLaw
import Proofs.Combinatorics.GNRSRealSubdivision
import Proofs.Combinatorics.GNRSRealMinor

/-!
# Padded partitions under changes of length and subdivision

The constants in both applications depend only on the order of the
excluded clique. On a finite subdivision the labels can always be
chosen in the same mesh, independent of the desired diameter.
-/

noncomputable section
open SimpleGraph

namespace GNRS.Problem.Lengths

open Chop
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {k : ℕ}

/-- A new positive edge weighting need not be reduced. Applying the
reduction theorem before the partition argument handles this case. -/
theorem partition (hl : Lengths G l) (hc : G.Connected)
    (ex : ¬ Minor (⊤ : SimpleGraph (Fin k)) G) {d : ℝ} (hd : 0 < d) :
    ∃ L : Word k → V → V,
      (∀ c x y, L c x = L c y → distance G l x y ≤ d) ∧
      (∀ x, ∃ c, ∀ y, distance G l x y ≤ alpha k * d → L c y = L c x) := by
  let _ := hl.metric hc
  have hw : Realized G := realized_of_distance hc (hl.reduce_eq hc)
  have hf : 0 < factor k := by linarith only [factor_ge k]
  obtain ⟨L, diam, pad⟩ := partition_family hw ex (div_pos hd hf)
  rw [mul_div_cancel₀ d hf.ne'] at diam
  rw [show d / factor k / 8 = alpha k * d by unfold alpha; ring] at pad
  exact ⟨L, diam, pad⟩

#print axioms partition

end GNRS.Problem.Lengths

namespace GNRS.Trace.Tight

open Chop ProbeLaw
variable {V : Type*} [Fintype V] {G : SimpleGraph V} (T : Tight G)
  (S : Finset T.Point) {k : ℕ}

/-- The common finite sample space supplies a partition law on the
original mesh, even if it will later be refined for the witnesses. -/
theorem mesh_partitions (hv : ∀ v, T.network.pt v ∈ S) (hk : 4 ≤ k)
    (ex : ¬ Problem.Minor (⊤ : SimpleGraph (Fin k)) G)
    {d t : ℝ} (hd : 0 < d) (ht : t ≤ alpha k * d) :
    Nonempty (PartitionLaw T.Point S (Word k) S d t (prob k)) :=
  mesh_law (T.sub_connected S hv)
    (realized_of_distance (T.sub_connected S hv) (T.sub_distance S hv))
    (T.sub_excludes S hk ex) hd ht

#print axioms mesh_partitions

end GNRS.Trace.Tight
