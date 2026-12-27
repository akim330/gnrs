import Proofs.Combinatorics.GNRSVortexRestrict
import Proofs.Combinatorics.GNRSVortexPrescribed
import Proofs.Combinatorics.GNRSSteinerScattering
import Proofs.Combinatorics.GNRSWidthTarget
import Proofs.Combinatorics.GNRSApplyAssembly

/-!
# One ordered vortex over a base with prescribed heights

The combinatorial version of §11.2 of `Papers/gnrs-article.tex`.
Use the fully proved scattering theorem on the components of the
base. Each connected-fiber contraction on the base preserves the
prohibition of crossing connections. This supplies both the width
bound for the terminal law and the excluded clique for localization.

The uniform bounded-treewidth law is an explicit hypothesis. The base
can be any graph with the componentwise height property, clique exclusion
and the indicated order obstruction. No separate terminal contraction,
host padding or host excluded-minor theorem is needed.
-/

noncomputable section
open scoped Classical
namespace GNRS.Vortex
open SimpleGraph Problem Steiner Extend
universe u

variable {V : Type u} [Fintype V] {G F : SimpleGraph V} {Z : Set V}
  {n w r : ℕ} {l : V → V → ℝ} {β : ℝ}

/-- Taking lengths inherited from the host on each intrinsic base
component automatically supplies the scattering inputs. -/
theorem Base.scattered (D : Base G Z F) (hl : Lengths G l)
    (ex : ¬ Minor (⊤ : SimpleGraph (Fin r)) F) :
    Scattered F l (scatteringCount r) (scatteringCount r) := by
  intro C
  apply scattering C.connected_toSimpleGraph (D.lengths hl C)
  exact fun hm => ex (hm.injective_map Subtype.val Subtype.val_injective (fun _ _ e => e))

/-- Simultaneous uniform height and exclusion bounds for arbitrary
bases with the given constants. Restriction to each component
keeps all positions and does not increase the bag size. -/
theorem upgrade (width : WidthTheorem.{u}) (r w : ℕ) (hb : 0 < β) :
    ∃ b : ℝ, 0 < b ∧ b ≤ β ∧
      ∀ {V : Type u} [Fintype V] {G F : SimpleGraph V} {Z : Set V} {n : ℕ},
        Ordered G Z F w n → (¬ Minor (⊤ : SimpleGraph (Fin r)) F) →
        Componentwise F β →
        (¬ Minor (⊤ : SimpleGraph (Fin (r + (3*w+1)))) G) ∧ Componentwise G b := by
  obtain ⟨P⟩ := Parameters.feasible
    (show 1 ≤ (scatteringCount r : ℝ) by exact_mod_cast count_pos r) (scatteringCount r)
  have hB := P.stretch_ge
  have v : 0 < P.stretch := zero_lt_one.trans_le hB
  obtain ⟨c,U,hc,hu,law⟩ := width (3*w) (1 / (4 * P.stretch)) (by positivity)
    (one_div_le_one_div_of_le (by norm_num) (by linarith only [hB]))
  let k := r + (3*w+1)
  refine ⟨factor k β (widthFactor P.stretch c U),
    factor_pos k hb (widthFactor_pos hB hc hu), factor_le_left k hb.le _, ?_⟩
  intro V _ G F Z n D ex comp
  have all := D.excludes_all ex
  refine ⟨all, fun C => ?_⟩
  let E := D.induce C.supp
  have exG : ¬ Minor (⊤ : SimpleGraph (Fin k)) (G.induce C.supp) :=
    fun hm => all (hm.injective_map Subtype.val Subtype.val_injective (fun _ _ e => e))
  have exF : ¬ Minor (⊤ : SimpleGraph (Fin r)) (F.induce C.supp) :=
    fun hm => ex (hm.injective_map Subtype.val Subtype.val_injective (fun _ _ e => e))
  apply E.toBase.prescribed_of_scattering C.connected_toSimpleGraph exG P hb hc hu
  · exact comp.subgraph Subtype.val Subtype.val_injective (fun _ _ e => e)
  · exact fun _ hl => E.toBase.scattered hl exF
  · intro f h gc
    obtain ⟨T,small⟩ := E.restored h
    exact law _ _ gc _ T small

/-- The graph predicate for the output of the surface cutting step.
The empty region and arbitrary disconnected graphs are allowed. -/
def Sphere (G : SimpleGraph V) (w : ℕ) : Prop :=
  ∃ (F : SimpleGraph V) (Z : Set V) (n : ℕ), Trace.TwoExcluded F ∧
    Nonempty (Ordered G Z F w n)

/-- For one ordered vortex over a base excluding the two Kuratowski
minors, the two remaining metric inputs are precisely the planar
height law and the uniform law on graphs of bounded treewidth. -/
theorem sphere (planar : PlanarHeight.{u}) (width : WidthTheorem.{u}) (w : ℕ) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧
      ∀ {V : Type u} [Fintype V] {G : SimpleGraph V}, Sphere G w →
        (¬ Minor (⊤ : SimpleGraph (Fin (5 + (3*w+1)))) G) ∧ Componentwise G b := by
  obtain ⟨β,hb,hb',base⟩ := planar.on_components
  obtain ⟨b,pos,le,applyV⟩ := upgrade width 5 w hb
  refine ⟨b,pos,le.trans hb',?_⟩
  rintro V _ G ⟨F,Z,n,ex,⟨D⟩⟩
  exact applyV D ex.1 (base ex)

#print axioms Base.scattered
#print axioms upgrade
#print axioms Sphere
#print axioms sphere

end GNRS.Vortex
