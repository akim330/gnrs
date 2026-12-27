import Proofs.Combinatorics.GNRSColumnMass
import Proofs.Combinatorics.GNRSColumnGeometry
import Proofs.Combinatorics.GNRSColumnChart

/-!
# The directed estimate for one column system

This is the simultaneous implication in §3.2 of the GNRS article. We
use only the restrictions of the comparison to the original vertices.
For adjacent active vertices the two ascending edge arms meet at an
active tip, so these vertices belong to one component. In the unrefined
system the same implication is automatic.
-/

noncomputable section
namespace GNRS.Column.System
open MeasureTheory Trace Problem SimpleGraph

variable {V Ω : Type*} [MeasurableSpace Ω] [Fintype V]
  {G : SimpleGraph V} {l : V → V → ℝ} (A : System V Ω)

/-- Two adjacent active vertices belong to one row. -/
def Linked (G : SimpleGraph V) : Prop :=
  ∀ ω x y, G.Adj x y → A.active ω x → A.active ω y → A.rel ω x y

/-- The same final activity relation is tested against a common chart
on each ball. There is no need to synchronize charts across balls. -/
def Compared (d : V → V → ℝ) (H : V → ℝ) : Prop :=
  ∀ x r, 0 < r → Nonempty (Comparison d H A.active A.μ x r)

/-- Apply the steep comparison on a ball of exactly the pair distance.
On a diagonal the implication is the identity. -/
lemma ascends (gc : G.Connected) (hl : Lengths G l) (o : V)
    (comp : A.Compared (distance G l) (distance G l o)) (ω : Ω) (x y : V)
    (steep : distance G l x y / 2 ≤ distance G l o y - distance G l o x) :
    A.active ω x → A.active ω y := by
  by_cases e : x = y
  · exact e ▸ id
  have pos := hl.dist_pos gc e
  obtain ⟨C⟩ := comp x _ pos
  exact C.steep pos rfl steep ω

/-- One detector is enough for *every* possible choice of endpoint.
At radius zero we can use the empty detector, since every vertex at
ordinary distance zero equals the center. -/
theorem loss_bound (gc : G.Connected) (hl : Lengths G l) (o : V)
    (adj : A.Linked G) (comp : A.Compared (distance G l) (distance G l o))
    (x : V) (r : ℝ) (hr : 0 ≤ r) :
    A.μ (A.loss x {y | distance G l x y + distance G l o x - distance G l o y ≤ r})
      ≤ ENNReal.ofReal (6 * r) := by
  have detector : ∃ E : Set Ω, A.μ E ≤ ENNReal.ofReal (6 * r) ∧
      ∀ ω ∉ E, ∀ z, distance G l x z ≤ 2 * r → A.active ω x → A.active ω z := by
    rcases hr.eq_or_lt with h | h
    · subst r
      refine ⟨∅, by simp, fun ω _ z hz => ?_⟩
      rw [mul_zero] at hz
      rw [hl.eq_of_zero gc (le_antisymm hz (hl.dist_nonneg gc _ _))]
      exact id
    · have pos : 0 < 2 * r := by positivity
      obtain ⟨C⟩ := comp x _ pos
      have lip (v : V) : |distance G l o v - distance G l o x| ≤ distance G l x v := by
        have t := hl.triangle gc o v x
        rw [hl.dist_symm gc v x] at t
        exact abs_le.mpr ⟨by linarith, by linarith only [hl.triangle gc o x v]⟩
      obtain ⟨E, _, small, agree⟩ := C.detector pos lip
      rw [show 3 * (2 * r) = 6 * r by ring] at small
      exact ⟨E, small, fun ω hω z hz => (agree ω hω z hz).mpr⟩
  obtain ⟨E, small, same⟩ := detector
  refine (measure_mono ?_).trans small
  rintro ω ⟨hx, y, hy, miss⟩
  by_contra hω
  obtain ⟨_, eq⟩ := component_of_small_slack gc hl o (A.active ω) (A.row ω)
    (fun u v e hu hv => A.row_eq (adj ω u v e hu hv)) (A.ascends gc hl o comp ω)
    x y r hr (same ω hω) hy hx
  exact miss (A.symm (A.row_true.mp ((congrFun eq x).symm.trans (A.row_true.mpr hx))))

/-- The bound in the exact finite-row interface, before mixing systems,
executions or schedules. -/
theorem directed (gc : G.Connected) (hl : Lengths G l) (o : V)
    (adj : A.Linked G) (comp : A.Compared (distance G l) (distance G l o)) :
    DirectedVariation A.law (distance G l) (distance G l o) Set.univ 6 :=
  A.variation _ _ _ (by norm_num) (A.loss_bound gc hl o adj comp)

#print axioms ascends
#print axioms loss_bound
#print axioms directed

end GNRS.Column.System
