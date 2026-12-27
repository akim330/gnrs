import Proofs.Combinatorics.GNRSVortexScattering
import Proofs.Combinatorics.GNRSExtendPrescribed

/-!
# Prescribed heights from the one-vortex inputs

For `lem:sphere` of `Papers/gnrs-article.tex`, separate the geometric
hypotheses from the proved metric steps. The base has the componentwise
height property. Its terminal contractions have uniform stretch `B`.
The remaining width-law input applies to the unweighted union of the
base quotient and the prescribed extra vortex edges. Width and
scattering are independent hypotheses here.
-/

noncomputable section
open scoped Classical
namespace GNRS.Vortex
open SimpleGraph Problem Steiner Extend

variable {V : Type*} {G F : SimpleGraph V} {Z : Set V}
  {B c U β b : ℝ} {k t : ℕ}

/-- A width-law hypothesis on precisely the unweighted graph obtained
after reinstalling the designated vortex edges. -/
def WidthInput (G : SimpleGraph V) (Z : Set V) (F : SimpleGraph V) (B c U : ℝ) : Prop :=
  ∀ f : V → Z, Labeled F Z ∅ f →
    (quotient F f ⊔ (G \ F).induce Z).Connected →
      Width (quotient F f ⊔ (G \ F).induce Z) (1 / (4 * B)) c U

namespace Base

variable [Fintype V] (D : Base G Z F)

include D

/-- Off the vortex region all edges are base edges, so the base
hypothesis applies by componentwise heredity. -/
theorem away (comp : Componentwise F β) : Componentwise (G.induce Zᶜ) β := by
  apply comp.subgraph (fun x : ↥(Zᶜ) => (x : V)) Subtype.val_injective
  intro x y e
  exact (D.cover x y e).resolve_right fun h => x.property h.1

/-- The metric conclusion of `lem:sphere` given the indicated
hypotheses. The empty region needs no terminal contractions. -/
theorem prescribed (gc : G.Connected) (ex : ¬ Minor (⊤ : SimpleGraph (Fin k)) G)
    (hb : 0 < β) (hB : 1 ≤ B) (hc : 0 < c) (hu : 0 < U)
    (comp : Componentwise F β)
    (source : Z.Nonempty → ∀ l, Lengths G l → ∃ f : V → Z, Reinstalled G Z F l B f)
    (width : WidthInput G Z F B c U) :
    Prescribed G (factor k β (widthFactor B c U)) := by
  by_cases hz : Z.Nonempty
  · apply prescribed_of_width gc ex hb hB hc hu (D.away comp)
    intro l hl
    obtain ⟨f, H⟩ := source hz l hl
    have hw : Width (quotient G f) (1 / (4 * B)) c U := by
      have hcon := H.graph.connected
      rw [H.eq] at hcon ⊢
      exact width f H.base hcon
    exact ⟨Z, inferInstance, quotient G f, weight G l Z, id, hw, H.graph.lengths,
      fun x y => (H.graph.bounds x y).1, fun x y => (H.graph.bounds x y).2⟩
  · have edges (x y : V) (e : G.Adj x y) : F.Adj x y :=
      (D.cover x y e).resolve_right fun h => hz ⟨x, h.1⟩
    exact (comp.connected_subgraph gc id Function.injective_id edges).weaken
      (factor_le_left k hb.le _)

/-- In particular the local metric input follows from scattering
with parameters uniform over all component weightings. -/
theorem prescribed_of_scattering (gc : G.Connected)
    (ex : ¬ Minor (⊤ : SimpleGraph (Fin k)) G) (P : Parameters b t)
    (hb : 0 < β) (hc : 0 < c) (hu : 0 < U)
    (comp : Componentwise F β)
    (sc : ∀ l, Lengths G l → Scattered F l b t)
    (width : WidthInput G Z F P.stretch c U) :
    Prescribed G (factor k β (widthFactor P.stretch c U)) :=
  D.prescribed gc ex hb P.stretch_ge hc hu comp
    (fun hz _ hl => D.of_parameters gc hl hz P (sc _ hl)) width

end Base

#print axioms WidthInput
#print axioms Base.away
#print axioms Base.prescribed
#print axioms Base.prescribed_of_scattering

end GNRS.Vortex
