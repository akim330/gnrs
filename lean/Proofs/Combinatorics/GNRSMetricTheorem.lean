import Proofs.Combinatorics.GNRSColumnPlanarRadial
import Proofs.Combinatorics.GNRSWidth
import Proofs.Combinatorics.GNRSAssemblyPrescribed
import Proofs.Combinatorics.GNRSReduction

/-!
# The metric assertion of GNRS for the full class of cellular trees

The only input to the implication for general excluded minors is
now the unweighted graph structure theorem. Unconditionally every
tree of pieces with the specified bounds admits the prescribed
height laws, and hence constant-distortion embeddings into finite
real ℓ₁. The distortion is independent even of the supplied bound
on adhesion size. The metric theorem uses no axiom for any external
graph theory result.
-/

noncomputable section
open scoped Classical
namespace GNRS.Problem
open SimpleGraph Assembly

universe u v

/-- The radial construction supplies the exact input of the general
passage to arbitrary prescribed contractions. -/
theorem planar_height : PlanarHeight.{u} := Column.planarRadial.planarHeight

/-- Exact prescribed heights on the full class of trees described
on the right side of the structure theorem. The constant precedes
even the adhesion bound and the number of pieces. -/
theorem cellular_prescribed (a g p w : ℕ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.Connected →
      ∀ (n k : ℕ) (T : Decomposition G n) (P : Pieces T k),
        P.Cellular a g p w → Prescribed G c := by
  obtain ⟨β,hb,_,cover⟩ :=
    Vortex.completed_height.{u} planar_height Extend.widthTheorem g p w
  obtain ⟨c,hc,le,h⟩ := assembly_prescribed.{u} a hb
  refine ⟨c,hc,le,?_⟩
  intro V _ G gc n k T P cell
  apply h V G gc n k T P
  intro i
  obtain ⟨Z,size,done⟩ := cell i
  exact ⟨Z,size,cover done⟩

/-- Give a noncontracting map with the original distortion convention
by using the constant height and scaling all cuts by the reciprocal. -/
theorem Prescribed.embeds {V : Type u} [Fintype V] {G : SimpleGraph V}
    {c : ℝ} (h : Prescribed G c) (hc : 0 < c) {l : V → V → ℝ} (hl : Lengths G l) :
    Embeds (distance G l) c⁻¹ := by
  obtain ⟨L,_,bounds⟩ := h.2 l hl (fun _ => 0) (fun x y => by
    rw [sub_zero, abs_zero]
    exact hl.dist_nonneg h.1 x y)
  exact embeds_of_edge_bounds h.1 hl L hc (fun x y => (bounds x y).1)
    (fun x y e => (bounds x y).2.trans (hl.dist_le_edge h.1 e))

/-- The GNRS estimate for all cellular trees, uniformly over all
positive symmetric lengths and with no bound on graph size. -/
theorem cellular_embeddings (a g p w : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.Connected →
      ∀ (n k : ℕ) (T : Decomposition G n) (P : Pieces T k),
        P.Cellular a g p w → ∀ l : V → V → ℝ, Lengths G l → Embeds (distance G l) C := by
  obtain ⟨c,hc,le,h⟩ := cellular_prescribed.{u} a g p w
  refine ⟨c⁻¹,(one_le_inv₀ hc).mpr le,?_⟩
  intro V _ G gc n k T P cell _ hl
  exact (h V G gc n k T P cell).embeds hc hl

/-- At one excluded order only the graph structure statement at
that same order is used. -/
theorem StructureAt.height {r : ℕ} (s : StructureAt.{u} r) : UniformHeight.{u} r :=
  s.uniform assembly planar_height Extend.widthTheorem

/-- The general GNRS conclusion, conditional solely on the
unweighted decomposition with constants uniform in each rank. -/
theorem gnrs_of_structure (s : StructureTheorem.{u}) : Conjecture.{u,v} :=
  conjecture_of_height (fun r => (s r).height)

#check gnrs_of_structure

#print axioms Column.planarRadial
#print axioms Extend.widthTheorem
#print axioms Assembly.assembly
#print axioms planar_height
#print axioms cellular_prescribed
#print axioms Prescribed.embeds
#print axioms cellular_embeddings
#print axioms StructureAt.height
#print axioms gnrs_of_structure

end GNRS.Problem
