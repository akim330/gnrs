import Proofs.Combinatorics.GNRSVortexCoreHeight

/-!
# The unweighted structure input for the GNRS argument

We use the following sufficient version of a graph minor structure
theorem. A piece can have a bounded set of exceptional vertices.
Each remaining component must be a subgraph of a finite connected
cellular core. Thus edges can be added to connect a vortex and a
component may belong to a larger connected core, including when it
contains none of the old perimeter vertices. This formulation
does not require a metric embedding, weights, a bound on the order
of the host, or any choices dependent on edge lengths.

`StructureTheorem` is an explicit hypothesis. Here we prove the
metric result for the class on its right-hand side.
-/

noncomputable section
open scoped Classical
namespace GNRS
open SimpleGraph Problem Assembly

universe u

namespace Vortex

/-- Componentwise subgraph containment in connected cores, including
the empty graph by vacuity. -/
def Completed (g p w : ℕ) {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ D : G.ConnectedComponent,
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W), Nonempty (Core H g p w) ∧
      ∃ f : D.supp → W, Function.Injective f ∧
        ∀ x y, (G.induce D.supp).Adj x y → H.Adj (f x) (f y)

/-- Arbitrary reweighting of a residual component is allowed. The
subgraph theorem constructs suitable lengths on its containing core. -/
theorem completed_height (planar : PlanarHeight.{u}) (width : Extend.WidthTheorem.{u})
    (g p w : ℕ) : ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧
      ∀ {V : Type u} [Fintype V] {G : SimpleGraph V}, Completed g p w G →
        Componentwise G b := by
  obtain ⟨b,hb,le,h⟩ := Core.height planar width g p w
  refine ⟨b,hb,le,?_⟩
  intro V _ G done D
  obtain ⟨W,_,H,⟨C⟩,f,inj,edge⟩ := done D
  exact (h C).subgraph D.connected_toSimpleGraph f inj edge

end Vortex

namespace Problem

/-- A finite decomposition with a common adhesion bound, apex count,
Euler genus, number of poles and vortex bag size. The bounds are
fixed before the host graph is chosen. -/
def StructureAt (r : ℕ) : Prop :=
  ∃ k a g p w : ℕ,
    ∀ {V : Type u} [Fintype V] {G : SimpleGraph V}, G.Connected →
      ¬ Minor (⊤ : SimpleGraph (Fin r)) G →
      ∃ (n : ℕ) (T : Decomposition G n) (P : Pieces T k),
        ∀ i, ∃ Z : Set (T.bag i), Z.ncard ≤ a ∧
          Vortex.Completed g p w ((P.piece i).induce Zᶜ)

/-- Only finite excluded cliques are required. The formal target
does not ask for algorithmic bounds on the parameters. -/
def StructureTheorem : Prop := ∀ r, StructureAt.{u} r

/-- The uniform conclusion at a single rank for which we have
structural data. The constants are chosen in the quantifier order
of the full conjecture. -/
theorem StructureAt.uniform {r : ℕ} (structure_input : StructureAt.{u} r)
    (assm : AssemblyTheorem.{u}) (planar : PlanarHeight.{u})
    (width : Extend.WidthTheorem.{u}) : UniformHeight.{u} r := by
  obtain ⟨k,a,g,p,w,cover⟩ := structure_input
  obtain ⟨β,hb,_,h⟩ := Vortex.completed_height planar width g p w
  exact assm.on_class r k a hb (@Vortex.Completed g p w) h cover

#print axioms Vortex.Completed
#print axioms Vortex.completed_height
#print axioms StructureAt
#print axioms StructureTheorem
#print axioms StructureAt.uniform

end Problem
end GNRS
