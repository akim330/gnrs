import Proofs.Combinatorics.GNRSVortexInstall

/-!
# Reinstallation from connected scattering

The terminal contraction theorem in `GNRSSteinerContraction` applies
to each component of the base with the same parameters. The resulting
global stretch is uniform over the number of components, all their
edge weights, and the vortex edges reinstalled in `lem:sphere`.
-/

noncomputable section
open scoped Classical
namespace GNRS.Vortex
open SimpleGraph Problem Steiner

universe u

variable {V : Type u} {G F : SimpleGraph V} {l : V → V → ℝ} {Z : Set V}
  {b : ℝ} {t : ℕ}

/-- Connected scattering on the base components for a fixed weighting.
There is no assumption on unweighted components of the whole host. -/
def Scattered (F : SimpleGraph V) (l : V → V → ℝ) (b : ℝ) (t : ℕ) : Prop :=
  ∀ C : F.ConnectedComponent,
    Scattering (F.induce C.supp) (fun x y : C.supp => l x y) b t

/-- Use a fixed choice of feasible parameters. -/
theorem Base.of_parameters [Fintype V] (D : Base G Z F) (gc : G.Connected)
    (hl : Lengths G l) (hz : Z.Nonempty) (P : Parameters b t) (sc : Scattered F l b t) :
    ∃ f : V → Z, Reinstalled G Z F l P.stretch f := by
  apply D.install gc hl P.stretch_ge
  intro C
  exact contract C.connected_toSimpleGraph (D.lengths hl C) (D.meets gc hz C) P (sc C)

/-- Use the uniform version of the Steiner theorem. The factor is
selected before the graphs, vortex region and lengths. -/
theorem of_scattering (b : ℝ) (hb : 1 ≤ b) (t : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (V : Type u) [Fintype V] (G F : SimpleGraph V)
      (Z : Set V) (l : V → V → ℝ), Base G Z F → G.Connected → Lengths G l →
        Z.Nonempty → Scattered F l b t → ∃ f : V → Z, Reinstalled G Z F l B f := by
  obtain ⟨B, hB, H⟩ := terminal_contractions.{u} b hb t
  refine ⟨B, hB, ?_⟩
  intro V _ G F Z l D gc hl hz sc
  apply D.install gc hl hB
  intro C
  exact H _ _ C.connected_toSimpleGraph _ (D.lengths hl C) (sc C) _ (D.meets gc hz C)

#print axioms Scattered
#print axioms Base.of_parameters
#print axioms of_scattering

end GNRS.Vortex
