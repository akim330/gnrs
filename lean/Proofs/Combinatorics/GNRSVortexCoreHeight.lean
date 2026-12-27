module

public import Proofs.Combinatorics.GNRSVortexBaseExcluded
public import Proofs.Combinatorics.GNRSVortexClean
public import Proofs.Combinatorics.GNRSVortexCutSphere
public import Proofs.Combinatorics.GNRSGeodesicDeletion

/-!
# Cutting a connected cellular core along ambient geodesics

For every positive weighting this constructs an actual deleted set,
a bounded ambient geodesic cover of it, and the one-vortex sphere
certificate on its complement. There are no planarity or cut-graph
hypotheses beyond the initial unweighted incidence data of `Core`.
The subsequent height estimate uses the two metric inputs from
§§6 and 9 of `Papers/gnrs-article.tex`.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Vortex.Core
open SimpleGraph Problem Extend

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {g p w : ℕ}

/-- The initial flag of the new perimeter may be any marked pole
flag. Even if there are no retained spokes, all poles are kept. -/
theorem cut (C : Core G g p w) (l : V → V → ℝ) (hl : Lengths G l) :
    ∃ Z, Geodesic.Covered G l (pathBound g p) Z ∧
      Sphere (G.induce Zᶜ) (bagBound g p w) := by
  have : Nonempty (Fin C.r) := ⟨⟨0,C.flags_pos⟩⟩
  obtain ⟨A,B,ho,hb,ht,J,hj,hJ,L,joins,eq,all⟩ := C.cut_data hl
  obtain ⟨x,hx⟩ := C.terminals
  let o := C.flag ⟨x,hx⟩
  have start : C.D.tail o ∈ A.retained (A.keep C.π B J) := by
    rw [show o = C.flag ⟨x,hx⟩ from rfl,C.pole]
    exact A.retained_pole _ _
  obtain ⟨hub,clean⟩ := A.gamma_clean C.D C.pole C.base ho hb ht hj joins eq all start
  have ex := A.gamma_excluded C.D ho hb ht hj joins eq all
  exact ⟨_,C.uniform A ho ht hj hJ hub ex clean⟩

/-- This is uniform in the weighting, all choices of flags and the
number of vertices. It includes singleton cores and an empty deletion.
The excluded clique needed for localization is derived by reweighting
the core around a hypothetical minor model. -/
theorem height (planar : PlanarHeight.{u}) (width : WidthTheorem.{u}) (g p w : ℕ) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧
      ∀ {V : Type u} [Fintype V] {G : SimpleGraph V}, Core G g p w → Prescribed G b := by
  obtain ⟨β,hb,le,hs⟩ := sphere planar width (bagBound g p w)
  let k := 5 + (3 * bagBound g p w + 1)
  let s := pathBound g p
  have hp : 0 < s := pathBound_pos g p
  refine ⟨factor (k + 2*s) β (1 / (8 * (s : ℝ))),factor_pos _ hb (by positivity),
    (factor_le_left _ hb.le _).trans le,?_⟩
  intro V _ G C
  apply Geodesic.prescribed C.connected hb hp
  intro l hl
  obtain ⟨Z,cover,S⟩ := C.cut l hl
  exact ⟨Z,cover,hs S⟩

end GNRS.Vortex.Core
